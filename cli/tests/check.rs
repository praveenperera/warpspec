//! `warpspec check` end to end: the generator, the cached runner build and the search on the
//! CPU, and on macOS the Metal backend, compared against TLC's counts and exit codes

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

use serde_json::Value;

use harness::{counts, generator, json, repo, run, stdout, target, warpspec};

#[test]
fn ewd998_n3_matches_tlc_in_human_and_json_output() {
    // CommunityModules is bundled into tla-gpu-gen, so EWD998 checks with no --lib
    let args = [
        "check",
        "specs/ewd998/EWD998.tla",
        "specs/ewd998/EWD998_N3_safety.cfg",
        "--cpu",
        "--threads",
        "8",
    ];
    let human = run(&args);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    assert!(
        text.contains("Model checking completed. No error has been found."),
        "{text}"
    );
    assert!(
        text.contains(
            "11238019 states generated, 1520618 distinct states found, 0 states left on queue."
        ),
        "{text}"
    );
    assert!(
        text.contains("The depth of the complete state graph search is 59."),
        "{text}"
    );
    assert!(text.contains("on the CPU (8 threads)"), "{text}");

    let out = run(&[&args[..], &["--json"]].concat());
    assert_eq!(out.status.code(), Some(0));
    let v = json(&out);
    assert_eq!(v["result"], "ok");
    assert_eq!(v["exit_code"], 0);
    assert_eq!(v["backend"], "cpu");
    assert_eq!(v["threads"], 8);
    assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
    // the human run just compiled this model
    assert_eq!(v["cache"]["hit"], true);
    assert!(v["violation"].is_null() && v["error"].is_null());
}

#[test]
fn spill_to_files_keeps_tlc_counts() {
    // a compact set of 1,024 buckets holds about 8,000 states, so EWD998 N = 3 flushes it
    // into runs many times, and 64 KiB of host memory sends most runs and chunks to files
    let dir = target().join("spill-cli");
    std::fs::create_dir_all(&dir).expect("spill dir");
    let out = run(&[
        "check",
        "specs/ewd998/EWD998.tla",
        "specs/ewd998/EWD998_N3_safety.cfg",
        "--cpu",
        "--threads",
        "8",
        "--compact",
        "1024",
        "--slots",
        "2^16",
        "--spill",
        dir.to_str().expect("utf-8"),
        "--spill-ram",
        "64K",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
    let spill = &v["runner"]["extra"]["spill"];
    assert!(spill["flushes"].as_u64().expect("flushes") > 100, "{v}");
    assert!(spill["file_runs"].as_u64().expect("file runs") > 0, "{v}");
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);

    let usage = run(&[
        "check",
        "specs/ewd998/EWD998.tla",
        "--cpu",
        "--spill",
        dir.to_str().expect("utf-8"),
    ]);
    assert_eq!(usage.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&usage.stderr).contains("--compact"),
        "{usage:?}"
    );
}

/// What a `gen-cpu-bfs` of `spec`'s runner, built by `warpspec check --build-only`, gives
/// with `args`
fn runner_bfs_output(spec: &str, args: &[&str]) -> Output {
    let built = run(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--build-only",
        "--json",
    ]);
    let v = json(&built);
    assert_eq!(built.status.code(), Some(0), "{v}");
    let runner = Path::new(v["cache"]["dir"].as_str().expect("a cache dir")).join("runner");
    Command::new(runner)
        .args([
            "gen-cpu-bfs",
            "--model",
            "user_spec",
            "--skip-liveness",
            "--no-trace",
        ])
        .args(args)
        .output()
        .expect("run the runner")
}

/// The JSON summary `runner_bfs_output` prints, and whether it succeeded
fn runner_bfs(spec: &str, args: &[&str]) -> (bool, Value) {
    let out = runner_bfs_output(spec, args);
    let summary = stdout(&out)
        .lines()
        .last()
        .and_then(|l| serde_json::from_str(l).ok())
        .unwrap_or(Value::Null);
    (out.status.success(), summary)
}

fn runner_counts(v: &Value) -> (u64, u64, u64) {
    (
        v["distinct"].as_u64().expect("distinct"),
        v["generated_all"].as_u64().expect("generated"),
        v["depth"].as_u64().expect("depth"),
    )
}

#[test]
fn symmetry_copies_of_visited_states_pass_unchecked_after_a_spill() {
    // the wrapped state breaks Inv, but its orbit's representative is Init's state, which a
    // run already holds once the search has spilled, so TLC never checks it
    let spec = "cli/tests/specs/SymWrap.tla";
    let (ok, fixed) = runner_bfs(spec, &["--threads", "4", "--slots", "1024"]);
    assert!(ok, "{fixed}");
    assert_eq!(runner_counts(&fixed), (41, 42, 41));
    let mut spilled = 0;
    for ram in ["256", "1K", "4K"] {
        let dir = target().join("symwrap-spill").join(ram);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("spill dir");
        let (ok, v) = runner_bfs(
            spec,
            &[
                "--threads",
                "4",
                "--auto-start",
                "16",
                "--auto-ram",
                ram,
                "--auto-spill-dir",
                dir.to_str().expect("utf-8"),
            ],
        );
        assert!(ok, "--auto-ram {ram}: {v}");
        assert_eq!(runner_counts(&v), (41, 42, 41), "--auto-ram {ram}");
        spilled += usize::from(v["extra"]["auto"]["spilled"] == true);
        assert_eq!(
            std::fs::read_dir(&dir).expect("spill dir").count(),
            0,
            "--auto-ram {ram}"
        );
    }
    assert!(spilled > 0, "no budget spilled");
}

#[test]
fn symmetry_keeps_inits_first_state_of_an_orbit_on_any_thread_count() {
    // Init lists x = a first in each orbit, and only x = b has a second successor
    let spec = "cli/tests/specs/SymInitWide.tla";
    for threads in ["1", "8"] {
        for table in [&[][..], &["--slots", "4096"][..]] {
            let mut args = vec!["--threads", threads];
            args.extend_from_slice(table);
            let (ok, v) = runner_bfs(spec, &args);
            assert!(ok, "{args:?}: {v}");
            assert_eq!(runner_counts(&v), (600, 1800, 1), "{args:?}");
        }
    }
}

#[test]
fn a_full_level_table_checks_only_new_successors() {
    // the level table holds one of the state's two successors, the copy of Init's state
    // that breaks Inv, and a visited state stands for it, so the run stops on the full
    // table alone
    let spec = "cli/tests/specs/SymFan.tla";
    let dir = target().join("symfan-spill");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("spill dir");
    let spill = |slots| {
        let mut args = vec![
            "--threads",
            "2",
            "--compact",
            "16",
            "--slots",
            slots,
            "--spill",
        ];
        args.extend([dir.to_str().expect("utf-8"), "--spill-ram", "0"]);
        args
    };
    let (ok, v) = runner_bfs(spec, &spill("64"));
    assert!(ok, "{v}");
    assert_eq!(runner_counts(&v), (7, 9, 7));
    let out = runner_bfs_output(spec, &spill("1"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(stderr.contains("checker error: table full"), "{stderr}");
    assert!(!stderr.contains("Inv"), "{stderr}");
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

#[test]
fn a_failing_spill_level_never_checks_a_copy_of_a_state_it_reached() {
    // depth 1 breaks Second first and then reaches more states than a batch, the last a
    // SYMMETRY copy of one far back that breaks First; TLC drops the copy and reports Second
    let dir = target().join("withheldcopy-spill");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("spill dir");
    let out = run(&[
        "check",
        "cli/tests/specs/WithheldCopy.tla",
        "--cpu",
        "--threads",
        "1",
        "--skip-liveness",
        "--compact",
        "16",
        "--slots",
        "1024",
        "--spill",
        dir.to_str().expect("utf-8"),
        "--spill-ram",
        "0",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(v["violation"]["property"], "Second", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{v}");
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

#[cfg(unix)]
#[test]
fn a_level_that_already_failed_writes_no_spill_file() {
    use std::os::unix::process::CommandExt;

    // Init's fifth state breaks Inv in the first chunk, and the table can neither hold the
    // rest of the level nor grow; a spill now would write its runs to a file larger than
    // the process may write, and that error would stand in for the violation
    let spec = "cli/tests/specs/WideInitInv.tla";
    let built = run(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--build-only",
        "--json",
    ]);
    let v = json(&built);
    let runner = Path::new(v["cache"]["dir"].as_str().expect("a cache dir")).join("runner");
    let dir = target().join("wideinitinv-spill");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("spill dir");
    let mut cmd = Command::new(runner);
    cmd.args([
        "gen-cpu-bfs",
        "--model",
        "user_spec",
        "--skip-liveness",
        "--no-trace",
    ])
    .args([
        "--threads",
        "4",
        "--auto-start",
        "16",
        "--auto-ram",
        "64K",
        "--auto-spill-dir",
    ])
    .arg(&dir);
    // SAFETY: signal and setrlimit are plain system calls, safe between fork and exec
    unsafe {
        cmd.pre_exec(|| {
            // past the limit a write fails with EFBIG rather than killing the process
            libc::signal(libc::SIGXFSZ, libc::SIG_IGN);
            let small = libc::rlimit {
                rlim_cur: 4096,
                rlim_max: 4096,
            };
            libc::setrlimit(libc::RLIMIT_FSIZE, &small);
            Ok(())
        });
    }
    let out = cmd.output().expect("run the runner");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(
        stderr.contains("checker error: invariant violated: Inv"),
        "{stderr}"
    );
    assert!(!stderr.contains("spilling"), "{stderr}");
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

#[test]
fn a_level_waiting_on_a_full_table_ends_promptly() {
    // most of the level waits for room in the table, and the states that wait are checked
    // in one pass over it, where probing the nearly full table for each took seconds
    let spec = "cli/tests/specs/FanFill.tla";
    let (ok, v) = runner_bfs(spec, &["--threads", "4", "--auto-start", "131072"]);
    assert!(ok, "{v}");
    assert_eq!(runner_counts(&v), (308_224, 615_424, 2));
    assert!(v["extra"]["auto"]["grows"].as_u64() >= Some(1), "{v}");
    let secs = v["seconds"].as_f64().expect("seconds");
    assert!(secs < 5.0, "{secs} s");
}

#[test]
fn lamport_mutex_finds_its_cfg_and_matches_tlc() {
    let out = run(&[
        "check",
        "specs/lamport_mutex/MCLamportMutex.tla",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert!(
        v["cfg"]
            .as_str()
            .expect("cfg")
            .ends_with("specs/lamport_mutex/MCLamportMutex.cfg"),
        "{v}"
    );
    assert_eq!(counts(&v), (724_274, 2_729_079, 61));
}

#[test]
fn invariant_violation_exits_12_and_names_the_invariant() {
    let json_run = run(&["check", "cli/tests/specs/Jugs.tla", "--cpu", "--json"]);
    assert_eq!(json_run.status.code(), Some(12));
    let v = json(&json_run);
    assert_eq!(v["result"], "violation");
    assert_eq!(v["exit_code"], 12);
    assert_eq!(v["violation"]["property"], "NotSolved");
    assert!(v["stats"].is_null());
    // the report has these fields only when --coverage and --dump-dot ask for them
    for key in ["coverage", "coverage_constraint_pruned", "dump_dot"] {
        assert!(v.get(key).is_none(), "{key} in {v}");
    }

    let human = run(&["check", "cli/tests/specs/Jugs.tla", "--cpu"]);
    assert_eq!(human.status.code(), Some(12));
    assert!(
        stdout(&human).contains("Error: Invariant NotSolved is violated."),
        "{}",
        stdout(&human)
    );
}

#[test]
fn deadlock_exits_11() {
    let out = run(&["check", "cli/tests/specs/Countdown.tla", "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(11));
    assert_eq!(json(&out)["result"], "deadlock");

    let human = run(&["check", "cli/tests/specs/Countdown.tla", "--cpu"]);
    assert_eq!(human.status.code(), Some(11));
    assert!(stdout(&human).contains("Error: Deadlock reached."));
}

/// A runtime tree pruned of its completion marker, as a CI cache's cleanup of `target/`
/// leaves it, is replaced safely even when concurrent checks race on the same pruned cache
#[test]
fn a_pruned_runtime_tree_is_rewritten() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let check = |spec: &str, backend: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["check", spec, "--cpu", "--cpu-backend", backend, "--json"])
            .arg("--cache-dir")
            .arg(cache.path())
            .env("WARPSPEC_GEN", generator())
            .current_dir(repo());
        json(&cmd.output().expect("run warpspec"))
    };

    // only a rustc build reads the tree, so a JIT check never writes it
    let jit = check("cli/tests/specs/Jugs.tla", "jit");
    assert_eq!(jit["result"], "violation", "{jit}");
    assert!(!cache.path().join("runtime").exists());

    // another spec builds the tree, so the racing Jugs checks below each build a runner
    let first = check("cli/tests/specs/Countdown.tla", "rustc");
    assert_eq!(first["result"], "deadlock", "{first}");
    let trees: Vec<PathBuf> = std::fs::read_dir(cache.path().join("runtime"))
        .expect("a runtime directory")
        .map(|e| e.expect("an entry").path())
        .collect();
    assert_eq!(trees.len(), 1, "{trees:?}");
    let tree = &trees[0];
    std::fs::remove_file(tree.join(".complete")).expect("the marker");
    std::fs::remove_dir_all(tree.join("host")).expect("the host sources");

    // four concurrent rustc checks race on the pruned tree: each invokes cargo against
    // runtime/<hash>/host, so a second process moving the first's tree aside would fail cargo
    let barrier = std::sync::Arc::new(std::sync::Barrier::new(4));
    let handles: Vec<_> = (0..4)
        .map(|_| {
            let barrier = barrier.clone();
            let cache_dir = cache.path().to_path_buf();
            std::thread::spawn(move || {
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
                cmd.args([
                    "check",
                    "cli/tests/specs/Jugs.tla",
                    "--cpu",
                    "--cpu-backend",
                    "rustc",
                    "--json",
                ])
                .arg("--cache-dir")
                .arg(&cache_dir)
                .env("WARPSPEC_GEN", generator())
                .current_dir(repo());
                barrier.wait();
                json(&cmd.output().expect("run warpspec"))
            })
        })
        .collect();
    for handle in handles {
        let v = handle.join().expect("worker panicked");
        assert_eq!(v["result"], "violation", "{v}");
    }
    assert!(tree.join(".complete").is_file());
    assert!(tree.join("host/Cargo.toml").is_file());
}

#[test]
fn false_assumption_exits_10() {
    let out = run(&[
        "check",
        "specs/regress/ParamAssume.tla",
        "specs/regress/ParamAssumeFalse.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(10));
    let v = json(&out);
    assert_eq!(v["result"], "error");
    assert_eq!(v["error"]["kind"], "assumption");
    assert_eq!(v["error"]["message"], "Error: ASSUME 1 is false.");
}

#[test]
fn unsupported_construct_exits_1_with_the_generators_reason() {
    let out = run(&[
        "check",
        "cli/tests/specs/Countdown.tla",
        "cli/tests/specs/CountdownView.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["result"], "stopped");
    assert_eq!(v["error"]["kind"], "generation");
    assert_eq!(v["error"]["message"], "VIEW is not supported");
}

#[test]
fn missing_gpu_gives_a_setup_hint() {
    let gpu = if cfg!(all(target_os = "macos", feature = "metal")) {
        "metal"
    } else {
        "cuda"
    };
    let out = warpspec(&["check", "cli/tests/specs/Jugs.tla", "--gpu", "--json"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "gpu_unavailable");
    assert_eq!(
        v["error"]["hint"],
        "unset WARPSPEC_NO_GPU (it keeps every check off the GPU), or rerun with --cpu",
        "{v}"
    );
    let off = &v["gpu_ineligible"];
    assert_eq!(off["backend"], gpu, "{v}");
    assert_eq!(off["outcome"], "refused", "{v}");
    assert_eq!(off["blockers"][0]["kind"], "device", "{v}");
    assert_eq!(off["blockers"][0]["subject"]["kind"], "env", "{v}");
    assert_eq!(
        off["blockers"][0]["subject"]["name"], "WARPSPEC_NO_GPU",
        "{v}"
    );

    // the default backend checks on the CPU instead, and says why
    let out = warpspec(&["check", "cli/tests/specs/Jugs.tla", "--json", "--no-trace"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(12));
    let v = json(&out);
    assert_eq!(v["backend"], "cpu");
    assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
    assert!(
        v["notes"]
            .as_array()
            .expect("notes")
            .iter()
            .any(|n| n == "checking on the CPU (--cpu skips this probe): WARPSPEC_NO_GPU is set"),
        "{v}"
    );
}

/// A one-word model whose sequence of a one-value type may grow past the 65,536 elements the
/// trace decoder takes, so Metal searches it but cannot decode its states; it reaches
/// `<<0, 0>>`, which violates Inv
fn long_seq_spec(dir: &Path) -> PathBuf {
    std::fs::write(
        dir.join("LongSeq.tla"),
        "---- MODULE LongSeq ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nTypeOK == x \\in Seq({0}) /\\ Len(x) <= 65537\nInit == x = <<>>\nNext == Len(x) < 65537 /\\ x' = Append(x, 0)\nInv == x /= <<0, 0>>\n====\n",
    )
    .expect("write spec");
    std::fs::write(
        dir.join("LongSeq.cfg"),
        "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write cfg");
    dir.join("LongSeq.tla")
}

/// WARPSPEC_CUDA_BACKEND picks how CUDA kernels compile, and a value that names no way stops
/// `--gpu` with the variable named
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn cuda_backend_names_a_compiler() {
    let out = warpspec(&["check", "cli/tests/specs/Jugs.tla", "--gpu", "--json"])
        .env("WARPSPEC_CUDA_BACKEND", "clang")
        .env("WARPSPEC_ARCH", "sm_120")
        // WARPSPEC_NO_GPU, set for the runs that must stay on the CPU, would stop it first
        .env_remove("WARPSPEC_NO_GPU")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let b = &v["gpu_ineligible"]["blockers"][0];
    assert_eq!(b["kind"], "device", "{v}");
    assert_eq!(b["subject"]["name"], "WARPSPEC_CUDA_BACKEND", "{v}");
    assert_eq!(
        b["reason"], "WARPSPEC_CUDA_BACKEND=clang is none of nvrtc, ptx and oxide",
        "{v}"
    );
}

/// A `--gpu --build-only` check for sm_120 on the default CUDA backend (a test sets
/// `WARPSPEC_CUDA_BACKEND` for another): no GPU probe, nothing downloaded unless a test allows
/// it, and a fresh cache
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_check(cache: &Path, extra: &[&str]) -> Command {
    nvrtc_check_of(&["cli/tests/specs/Jugs.tla"], cache, extra)
}

/// [`nvrtc_check`] of the spec (and cfg) `spec`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_check_of(spec: &[&str], cache: &Path, extra: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check")
        .args(spec)
        .args(["--gpu", "--build-only"])
        .args(extra)
        .arg("--cache-dir")
        .arg(cache)
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_ARCH", "sm_120")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_INSTALL_NVRTC")
        .stdin(std::process::Stdio::null())
        .current_dir(repo());
    cmd
}

/// Under `WARPSPEC_CUDA_BACKEND=nvrtc`, a WARPSPEC_NVRTC that does not load stops `--gpu`
/// with the variable named, and even `--install-nvrtc` downloads nothing in its place
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn a_broken_nvrtc_override_is_never_replaced_by_a_download() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json", "--install-nvrtc"])
        .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
        .env("WARPSPEC_NVRTC", "/nowhere/libnvrtc.so.13")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let b = &v["gpu_ineligible"]["blockers"][0];
    assert_eq!(b["kind"], "device", "{v}");
    assert_eq!(b["subject"]["kind"], "env", "{v}");
    assert_eq!(b["subject"]["name"], "WARPSPEC_NVRTC", "{v}");
    assert_eq!(b["hint"], "fix or unset WARPSPEC_NVRTC", "{v}");
    let reason = b["reason"].as_str().expect("a reason");
    assert!(
        reason.starts_with("WARPSPEC_NVRTC=/nowhere/libnvrtc.so.13 does not load"),
        "{v}"
    );
    assert!(!cache.path().join("nvrtc").exists());
}

/// With `WARPSPEC_CUDA_BACKEND` unset the kernels are written as PTX by the built-in emitter,
/// with no note asking for NVRTC and nothing looked up or downloaded: a check with `--json`
/// (or any run without a terminal) never asks, whether or not this machine has NVRTC. A model
/// with 128-bit integers takes the same path
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn the_default_cuda_backend_writes_ptx_and_fetches_nothing() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    for spec in [&["cli/tests/specs/Jugs.tla"][..], &WIDE[..]] {
        let out = nvrtc_check_of(spec, cache.path(), &["--json"])
            .env_remove("WARPSPEC_NVRTC")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{spec:?}: {v}");
        assert_eq!(v["result"], "built", "{v}");
        assert_eq!(
            Path::new(v["cache"]["dir"].as_str().expect("a dir")),
            cache.path().join("ptx"),
            "{v}"
        );
        let notes = v["notes"].to_string();
        assert!(
            notes.contains("with the built-in direct PTX emitter"),
            "{v}"
        );
        assert!(
            !notes.contains("NVRTC") && !notes.contains("install-nvrtc"),
            "{v}"
        );
    }
    assert!(!cache.path().join("cuda").exists());
    assert!(!cache.path().join("nvrtc").exists());
}

/// A download `--install-nvrtc` asks for that fails (here a `curl` that cannot connect), for a
/// model the direct PTX emitter refuses (an arch older than sm_70), is named among the
/// check's blockers, ahead of the refusal. Linux only, where warpspec pins a download and the
/// fake `curl` runs. Skipped where an NVRTC is installed
#[test]
#[cfg(target_os = "linux")]
fn a_failed_nvrtc_download_is_named_where_direct_ptx_refuses() {
    use std::os::unix::fs::PermissionsExt;

    if let Ok(n) = warpspec_cuda::nvrtc::Nvrtc::load() {
        eprintln!(
            "skipped: this machine has NVRTC at {} ({})",
            n.path,
            n.source.name()
        );
        return;
    }
    let bin = tempfile::tempdir().expect("a temporary directory");
    let curl = bin.path().join("curl");
    std::fs::write(
        &curl,
        "#!/bin/sh\necho 'curl: (7) Failed to connect' >&2\nexit 7\n",
    )
    .expect("write the fake curl");
    std::fs::set_permissions(&curl, std::fs::Permissions::from_mode(0o755))
        .expect("make the fake curl executable");
    let path = std::env::join_paths(std::iter::once(bin.path().to_path_buf()).chain(
        std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default()),
    ))
    .expect("a PATH");
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json", "--install-nvrtc"])
        .env_remove("WARPSPEC_NVRTC")
        .env("WARPSPEC_ARCH", "sm_61")
        .env("PATH", &path)
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    let reasons: Vec<&str> = v["gpu_ineligible"]["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .map(|b| b["reason"].as_str().expect("a reason"))
        .collect();
    assert_eq!(reasons.len(), 2, "{v}");
    assert!(
        reasons[0].starts_with("could not install NVRTC")
            && reasons[0].contains("curl")
            && reasons[0].contains("Failed to connect"),
        "{v}"
    );
    assert_eq!(
        reasons[1], "the direct PTX backend targets sm_70 and newer, not sm_61",
        "{v}"
    );
}

/// A model whose state packs into a 124-bit integer, which the direct PTX backend holds as a
/// pair of 64-bit integers on every platform, and NVRTC as an `__int128` off Windows
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const WIDE: [&str; 2] = [
    "specs/regress/VariantMsgs.tla",
    "specs/regress/VariantMsgsTrace.cfg",
];

/// What the direct PTX emitter refuses, an arch older than sm_70, the default backend hands
/// to NVRTC, found only then: where NVRTC compiles it the check says why it did, and
/// otherwise the refusal names both reasons, downloading nothing without consent
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn the_default_cuda_backend_takes_nvrtc_for_what_direct_ptx_refuses() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json"])
        .env("WARPSPEC_ARCH", "sm_61")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    let refusal = "the direct PTX backend targets sm_70 and newer, not sm_61";
    if out.status.code() == Some(0) {
        assert_eq!(v["result"], "built", "{v}");
        assert_eq!(
            Path::new(v["cache"]["dir"].as_str().expect("a dir")),
            cache.path().join("cuda"),
            "{v}"
        );
        assert!(
            v["notes"].to_string().contains(&format!(
                "compiled with NVRTC: the direct PTX backend cannot run this model ({refusal})"
            )),
            "{v}"
        );
    } else {
        // no NVRTC, or one too new for sm_61: both reasons, the PTX emitter's among them
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
        let reasons: Vec<&str> = v["gpu_ineligible"]["blockers"]
            .as_array()
            .expect("blockers")
            .iter()
            .map(|b| b["reason"].as_str().expect("a reason"))
            .collect();
        assert_eq!(reasons.len(), 2, "{v}");
        assert!(reasons.contains(&refusal), "{v}");
    }
    assert!(!cache.path().join("nvrtc").exists());
    let ptx = cache.path().join("ptx");
    assert!(
        !ptx.exists() || std::fs::read_dir(&ptx).expect("ptx/").next().is_none(),
        "{v}"
    );
}

/// `WARPSPEC_CUDA_BACKEND=ptx` writes a model with a 124-bit state variable as PTX, its
/// 128-bit integers in register pairs, on Windows too, whose NVRTC has no 128-bit integers
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_writes_a_128_bit_model() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check_of(&WIDE, cache.path(), &["--json"])
        .env("WARPSPEC_CUDA_BACKEND", "ptx")
        .env("WARPSPEC_ARCH", "sm_89")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "built", "{v}");
    assert!(v["gpu_ineligible"].is_null(), "{v}");
    let key = v["cache"]["key"].as_str().expect("a key");
    let text =
        std::fs::read_to_string(cache.path().join(format!("ptx/{key}.ptx"))).expect("the PTX");
    // the 128-bit subtraction in Next borrows from the low half into the high
    assert!(
        text.contains("sub.cc.u64") && text.contains("subc.u64"),
        "{text:.300}"
    );
}

/// `WARPSPEC_CUDA_BACKEND=ptx` writes the kernels as PTX even where NVRTC is installed, and
/// caches them under `ptx/`, apart from NVRTC's `cuda/`: an NVRTC build of the same model
/// (where there is one) keys and stores its own, and a second PTX check reads its PTX back,
/// keyed by the model, so it lowers and emits nothing
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_kernels_cache_apart_from_nvrtc() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let ptx = || {
        let out = nvrtc_check(cache.path(), &["--json"])
            .env("WARPSPEC_CUDA_BACKEND", "ptx")
            .env("WARPSPEC_ARCH", "sm_89")
            .output()
            .expect("run warpspec");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        json(&out)
    };
    let cold = ptx();
    assert_eq!(cold["result"], "built", "{cold}");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    let dir = cache.path().join("ptx");
    assert_eq!(
        Path::new(cold["cache"]["dir"].as_str().expect("a dir")),
        dir,
        "{cold}"
    );
    let key = cold["cache"]["key"].as_str().expect("a key").to_string();
    let text = std::fs::read_to_string(dir.join(format!("{key}.ptx"))).expect("the PTX");
    assert!(text.contains(".target sm_89"), "{text:.200}");
    for k in [
        "ws_seed",
        "ws_expand",
        "ws_filter",
        "ws_vinsert",
        "ws_fingerprints",
    ] {
        assert!(text.contains(&format!(".entry {k}(")), "{k}");
    }
    let notes = cold["notes"].to_string();
    assert!(!notes.contains("fallback"), "{cold}");
    assert!(
        notes.contains("with the built-in direct PTX emitter"),
        "{cold}"
    );
    assert!(!cache.path().join("cuda").exists());
    let warm = ptx();
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["key"], key.as_str(), "{warm}");
    // reading the PTX back is all a warm build does
    let build_s = warm["timings"]["build_s"].as_f64().expect("build_s");
    assert!(build_s < 0.05, "{warm}");

    if warpspec_cuda::nvrtc::Nvrtc::load().is_err() {
        eprintln!("no NVRTC here: the NVRTC half is skipped");
        return;
    }
    let out = nvrtc_check(cache.path(), &["--json"])
        .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
        .env("WARPSPEC_ARCH", "sm_89")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(v["result"], "built", "{v}");
    assert_eq!(v["cache"]["hit"], false, "{v}");
    assert_ne!(v["cache"]["key"], key.as_str(), "{v}");
    assert_eq!(
        Path::new(v["cache"]["dir"].as_str().expect("a dir")),
        cache.path().join("cuda"),
        "{v}"
    );
}

/// `warpspec install-nvrtc` against NVIDIA's server: the pinned archive downloads, matches its
/// SHA-256 and unpacks NVRTC beside its builtins, and a check compiles the model's kernels with
/// that copy, which is on no loader path. Needs the network, so run it by name:
/// `cargo test -p warpspec --test check -- --ignored installs_nvidia_s_nvrtc`
#[test]
#[ignore = "downloads about 75-115 MB from NVIDIA"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn installs_nvidia_s_nvrtc_and_compiles_with_it() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let install = || {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["install-nvrtc", "--json", "--cache-dir"])
            .arg(cache.path())
            .env("WARPSPEC_ARCH", "sm_120")
            .output()
            .expect("run warpspec");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        json(&out)
    };
    let v = install();
    assert_eq!(v["nvrtc"]["downloaded"], true, "{v}");
    assert_eq!(
        v["eula"], "https://docs.nvidia.com/cuda/eula/index.html",
        "{v}"
    );
    let url = v["nvrtc"]["url"].as_str().expect("a url");
    assert!(
        url.starts_with("https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/"),
        "{v}"
    );
    let library = v["nvrtc"]["library"]
        .as_str()
        .expect("a library")
        .to_string();
    let builtins = v["nvrtc"]["builtins"].as_str().expect("builtins");
    assert!(
        library.starts_with(&cache.path().display().to_string()),
        "{v}"
    );
    assert_eq!(
        Path::new(builtins).parent(),
        Path::new(&library).parent(),
        "{v}"
    );
    // a second run finds it in place
    assert_eq!(install()["nvrtc"]["downloaded"], false);

    let out = nvrtc_check(cache.path(), &["--json"])
        .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
        .env("WARPSPEC_NVRTC", &library)
        .output()
        .expect("run warpspec");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v = json(&out);
    assert_eq!(v["result"], "built", "{v}");
}

/// `--build-only` for an arch, on a machine with NVRTC and no GPU: the model compiles in this
/// process, with no runner built, and a second check of it loads the kernels from the cache
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_builds_kernels_ahead_without_a_gpu() {
    let nvrtc = match warpspec_cuda::nvrtc::Nvrtc::load() {
        Ok(n) => n,
        Err(e) => {
            eprintln!("skipped: no NVRTC on this machine ({e})");
            return;
        }
    };
    // the newest target this NVRTC has, so the test runs with whichever toolkit is installed
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    let arch = format!("sm_{}", archs.last().expect("a target"));
    let cache = tempfile::tempdir().expect("a temporary directory");
    let build = || {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "cli/tests/specs/Jugs.tla",
                "--gpu",
                "--build-only",
                "--json",
            ])
            .arg("--cache-dir")
            .arg(cache.path())
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_ARCH", &arch)
            .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
            .env_remove("WARPSPEC_NO_GPU")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        assert_eq!(
            out.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        json(&out)
    };
    let cold = build();
    assert_eq!(cold["result"], "built", "{cold}");
    assert_eq!(cold["backend"], "gpu", "{cold}");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    let key = cold["cache"]["key"].as_str().expect("a cache key");
    let kernels = cache.path().join("cuda");
    assert_eq!(
        Path::new(cold["cache"]["dir"].as_str().expect("a dir")),
        kernels
    );
    let cubin = std::fs::read(kernels.join(format!("{key}.cubin"))).expect("the CUBIN");
    assert_eq!(&cubin[..4], b"\x7fELF");
    let ptx = std::fs::read_to_string(kernels.join(format!("{key}.ptx"))).expect("the PTX");
    for k in [
        "ws_seed",
        "ws_expand",
        "ws_filter",
        "ws_vinsert",
        "ws_fingerprints",
    ] {
        assert!(
            ptx.contains(&format!(".entry {k}(")),
            "{k} is missing from the PTX"
        );
    }
    // nothing of the per-spec runner: no model directory and no cargo target
    assert!(!cache.path().join("models").exists());
    assert!(!cache.path().join("target").exists());

    let warm = build();
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["key"], key, "{warm}");
}

/// A target the installed NVRTC does not compile for stops `--gpu` with the toolkit and the
/// targets it has named, not as a fault in the model's lowering
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_names_a_target_it_does_not_support() {
    if let Err(e) = warpspec_cuda::nvrtc::Nvrtc::load() {
        eprintln!("skipped: no NVRTC on this machine ({e})");
        return;
    }
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "cli/tests/specs/Jugs.tla",
            "--gpu",
            "--build-only",
            "--json",
        ])
        .arg("--cache-dir")
        .arg(cache.path())
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_ARCH", "sm_10")
        .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
        .env_remove("WARPSPEC_NO_GPU")
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
    let b = &v["gpu_ineligible"]["blockers"][0];
    assert_eq!(b["kind"], "device", "{v}");
    assert_eq!(b["subject"]["name"], "WARPSPEC_ARCH", "{v}");
    let reason = b["reason"].as_str().expect("a reason");
    assert!(
        reason.contains("does not compile for sm_10; it supports sm_"),
        "{v}"
    );
}

/// The generator's `--gpu-eligibility`: what keeps a model off the GPU, named and placed in
/// the spec, with how to make it GPU-eligible
#[test]
fn generator_names_what_keeps_a_model_off_the_gpu() {
    let dir = tempfile::tempdir().expect("temp dir");
    let generate = |spec: &str, cfg: &str, extra: &[&str]| -> Value {
        let gpu = dir.path().join("gpu.json");
        let status = Command::new(generator())
            .arg(repo().join(spec))
            .arg(repo().join(cfg))
            .arg(dir.path().join("model.rs"))
            .arg("--gpu-eligibility")
            .arg(&gpu)
            .args(extra)
            .output()
            .expect("run tla-gpu-gen");
        assert!(
            status.status.success(),
            "{spec}: {}",
            String::from_utf8_lossy(&status.stderr)
        );
        serde_json::from_str(&std::fs::read_to_string(&gpu).expect("gpu.json")).expect("JSON")
    };
    let msl = dir.path().join("model.metal");
    let meta = msl.with_extension("json");
    let msl = msl.to_str().expect("utf-8 path");

    // a model Metal holds leaves its MSL, for the next model to replace or remove
    generate(
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        &["--skip-liveness", "--emit-msl", msl],
    );
    assert!(Path::new(msl).exists() && meta.exists());

    // only the C lowering writes the IR, so a refused MSL lowering leaves a `.lir` beside it
    let lir = Path::new(msl).with_extension("lir");
    std::fs::write(&lir, "not the generator's").expect("write the file");

    // box's 15 records take 124 bits, which Metal's 64-bit integers cannot hold
    let v = generate(
        "specs/regress/VariantMsgs.tla",
        "specs/regress/VariantMsgsTrace.cfg",
        &["--emit-msl", msl],
    );
    let b = &v["blockers"][0];
    assert_eq!(v["blockers"].as_array().map(Vec::len), Some(1), "{v}");
    assert_eq!(
        (&b["kind"], &b["bits"], &b["limit"]),
        (&"wide_integer".into(), &124.into(), &64.into()),
        "{v}"
    );
    assert_eq!(b["subject"]["kind"], "variable");
    assert_eq!(b["subject"]["name"], "box");
    assert_eq!(
        (&b["location"]["line"], &b["location"]["column"]),
        (&6.into(), &11.into())
    );
    assert!(
        b["hint"]
            .as_str()
            .expect("hint")
            .contains("`Len(box) <= 7`"),
        "{v}"
    );
    assert!(
        !Path::new(msl).exists() && !meta.exists(),
        "no MSL, not even the last model's, for a model Metal cannot hold"
    );
    assert_eq!(
        std::fs::read_to_string(&lir).expect("the file beside the MSL"),
        "not the generator's"
    );

    // the eligibility file may not take the MSL metadata's place
    let out = Command::new(generator())
        .arg(repo().join("specs/regress/LiveCounter.tla"))
        .arg(repo().join("specs/regress/LiveCounter.cfg"))
        .arg(dir.path().join("model.rs"))
        .args(["--emit-msl", msl, "--gpu-eligibility"])
        .arg(&meta)
        .output()
        .expect("run tla-gpu-gen");
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("is the same file as --emit-msl's metadata"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );

    // a layout the trace decoder refuses costs only the GPU trace, so Metal still searches
    let specs = tempfile::tempdir().expect("temp dir");
    let long = long_seq_spec(specs.path());
    let long = long.to_str().expect("utf-8 temp dir");
    let v = generate(long, &long.replace(".tla", ".cfg"), &["--emit-msl", msl]);
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");
    let m: Value =
        serde_json::from_str(&std::fs::read_to_string(&meta).expect("metadata")).expect("JSON");
    assert!(Path::new(msl).exists() && m["layout"].is_null(), "{m}");
    assert_eq!(
        m["layout_error"],
        "variable x: a sequence of up to 65537 elements, past the 65536 a state can hold",
        "{m}"
    );

    // the CUDA lowering holds 128 bits, so without --emit-msl nothing keeps it off the GPU
    let v = generate(
        "specs/regress/VariantMsgs.tla",
        "specs/regress/VariantMsgsTrace.cfg",
        &[],
    );
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");

    // each liveness PROPERTY, at its definition; --skip-liveness leaves none
    let v = generate(
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        &[],
    );
    let names: Vec<(&str, u64)> = v["blockers"]
        .as_array()
        .expect("blockers")
        .iter()
        .map(|b| {
            assert_eq!(b["kind"], "liveness", "{v}");
            assert_eq!(b["subject"]["kind"], "property", "{v}");
            (
                b["subject"]["name"].as_str().expect("name"),
                b["location"]["line"].as_u64().expect("line"),
            )
        })
        .collect();
    assert_eq!(
        names,
        [
            ("ReachesN", 16),
            ("InfOftenZero", 17),
            ("ZeroLeadsToN", 18),
            ("Steps", 19)
        ]
    );
    let v = generate(
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        &["--skip-liveness"],
    );
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");
    // Metal runs the liveness pass its lowering translated, so nothing keeps it off
    let v = generate(
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        &["--emit-msl", msl],
    );
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");
    let m: Value =
        serde_json::from_str(&std::fs::read_to_string(&meta).expect("metadata")).expect("JSON");
    assert_eq!(
        m["liveness"]["lowered"]["checks"].as_array().map(Vec::len),
        Some(3),
        "{m}"
    );

    // but not under a SYMMETRY, whose classes its pass does not reduce by
    let spec = dir.path().join("SymOwner.tla");
    std::fs::write(
        &spec,
        "---- MODULE SymOwner ----\nEXTENDS TLC\nCONSTANTS A, B\nVARIABLE owner\n\
         Init == owner \\in {A, B}\nNext == owner' \\in {A, B}\n\
         Spec == Init /\\ [][Next]_owner\nPerms == Permutations({A, B})\n\
         Owned == [][owner' \\in {A, B}]_owner\n====\n",
    )
    .expect("write SymOwner.tla");
    let cfg = dir.path().join("SymOwner.cfg");
    std::fs::write(
        &cfg,
        "CONSTANTS A = A B = B\nSPECIFICATION Spec\nSYMMETRY Perms\nPROPERTY Owned\n",
    )
    .expect("write SymOwner.cfg");
    let v = generate(
        spec.to_str().expect("utf-8 path"),
        cfg.to_str().expect("utf-8 path"),
        &["--emit-msl", msl],
    );
    let b = &v["blockers"][0];
    assert_eq!(v["blockers"].as_array().map(Vec::len), Some(1), "{v}");
    assert_eq!(
        (&b["kind"], &b["subject"]["name"]),
        (&"liveness".into(), &"Owned".into()),
        "{v}"
    );
    assert!(
        b["reason"].as_str().expect("reason").contains("SYMMETRY"),
        "{v}"
    );
    assert!(
        b["hint"].as_str().expect("hint").contains("drop SYMMETRY"),
        "{v}"
    );

    // a PROPERTY that folds to TRUE leaves the liveness pass nothing to check
    let spec = dir.path().join("Toggle.tla");
    std::fs::write(
        &spec,
        "---- MODULE Toggle ----\nVARIABLE b\nInit == b = FALSE\nNext == b' = ~b\n\
         Spec == Init /\\ [][Next]_b\nTrivial == <>TRUE\n====\n",
    )
    .expect("write Toggle.tla");
    let cfg = dir.path().join("Toggle.cfg");
    std::fs::write(&cfg, "SPECIFICATION Spec\nPROPERTY Trivial\n").expect("write Toggle.cfg");
    let v = generate(
        spec.to_str().expect("utf-8 path"),
        cfg.to_str().expect("utf-8 path"),
        &[],
    );
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");
}

/// The Metal backend: the model lowered to MSL and searched in-process, with no runner build
#[cfg(all(target_os = "macos", feature = "metal"))]
mod metal {
    use super::*;

    #[test]
    fn ewd998_n3_matches_tlc_on_metal() {
        let out = run(&[
            "check",
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
            "--gpu",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "metal");
        assert!(
            v["device"].as_str().expect("device").ends_with("(Metal)"),
            "{v}"
        );
        assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
        // no runner was built or cached
        assert!(v["cache"].is_null(), "{v}");
    }

    #[test]
    fn compact_and_spill_on_metal_keep_tlc_counts() {
        // 1,024 buckets hold about 8,000 states, so EWD998 N = 3 flushes the compact set into
        // runs many times, and 64 KiB of host memory sends most runs and chunks to files
        let dir = target().join("spill-cli-metal");
        std::fs::create_dir_all(&dir).expect("spill dir");
        let out = run(&[
            "check",
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
            "--gpu",
            "--compact",
            "1024",
            "--frontier",
            "2^12",
            "--spill",
            dir.to_str().expect("utf-8"),
            "--spill-ram",
            "64K",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["backend"], "metal");
        assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
        let spill = &v["runner"]["extra"]["spill"];
        assert!(spill["flushes"].as_u64().expect("flushes") > 100, "{v}");
        assert!(spill["file_runs"].as_u64().expect("file runs") > 0, "{v}");
        assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);

        // without --spill a set too small for the model stops as a capacity error
        let full = run(&[
            "check",
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
            "--gpu",
            "--compact",
            "2^14",
            "--json",
        ]);
        let v = json(&full);
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["error"]["kind"], "capacity", "{v}");
        assert!(
            v["error"]["hint"]
                .as_str()
                .expect("hint")
                .contains("--compact"),
            "{v}"
        );
    }

    #[test]
    fn symmetry_on_metal_keeps_the_orbit_member_init_lists_first() {
        // which member of an orbit is expanded sets the generated count, and parallel seeding
        // raced for it, so one run in a few could pass by luck
        for _ in 0..8 {
            let out = run(&["check", "specs/regress/SymSeedOrder.tla", "--gpu", "--json"]);
            assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
            let v = json(&out);
            assert_eq!(v["backend"], "metal");
            assert_eq!(counts(&v), (64, 192, 1), "{v}");
        }
    }

    #[test]
    fn violation_on_metal_names_the_invariant_with_its_gpu_trace() {
        let out = run(&["check", "cli/tests/specs/Jugs.tla", "--gpu", "--json"]);
        assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["violation"]["property"], "NotSolved");
        let steps = v["trace"].as_array().expect("trace array");
        assert_eq!(steps.len(), 7, "{v}");
        assert_eq!(steps[6]["vars"]["big"], 4, "{v}");
        // no runner was built to trace it
        assert!(v["cache"].is_null(), "{v}");

        let bare = run(&[
            "check",
            "cli/tests/specs/Jugs.tla",
            "--gpu",
            "--json",
            "--no-trace",
        ]);
        assert_eq!(bare.status.code(), Some(12));
        let v = json(&bare);
        assert_eq!(v["violation"]["property"], "NotSolved");
        assert!(v["trace"].is_null(), "{v}");
    }

    /// A directory whose `cargo`, `rustc` and `rustup` log their arguments to `calls` and fail
    fn failing_toolchain(dir: &Path) -> PathBuf {
        use std::os::unix::fs::PermissionsExt;

        let calls = dir.join("calls");
        for tool in ["cargo", "rustc", "rustup"] {
            let shim = dir.join(tool);
            std::fs::write(
                &shim,
                format!(
                    "#!/bin/sh\necho \"{tool} $*\" >> '{}'\nexit 1\n",
                    calls.display()
                ),
            )
            .expect("write shim");
            std::fs::set_permissions(&shim, std::fs::Permissions::from_mode(0o755))
                .expect("make shim executable");
        }
        calls
    }

    /// `warpspec check --gpu` where the only `cargo` and `rustc` on PATH fail
    fn run_without_rust(dir: &Path, args: &[&str]) -> Output {
        // build the generator first, since that cargo belongs to the test, not to warpspec
        let generator = generator();
        let mut cmd = warpspec(args);
        cmd.env("PATH", format!("{}:/usr/bin:/bin", dir.display()))
            .env("WARPSPEC_GEN", generator)
            .env("CARGO", dir.join("cargo"))
            .env("RUSTC", dir.join("rustc"))
            .env_remove("RUSTC_WRAPPER")
            .env_remove("RUSTUP_TOOLCHAIN");
        cmd.output().expect("run warpspec")
    }

    /// The trace in a human report: from its `Error:` line up to the times
    fn trace_text(o: &Output) -> String {
        let out = stdout(o);
        let start = out
            .find("Error: ")
            .unwrap_or_else(|| panic!("no trace in {out}"));
        let end = out.find("Times: ").unwrap_or(out.len());
        out[start..end].to_string()
    }

    #[test]
    fn metal_traces_need_no_rust_toolchain() {
        let dir = tempfile::tempdir().expect("temp dir");
        let calls = failing_toolchain(dir.path());

        // a violation with sets, sequences, records, functions and model values, as TLC prints it
        let rich = run_without_rust(
            dir.path(),
            &["check", "specs/regress/TraceRich.tla", "--gpu"],
        );
        assert_eq!(rich.status.code(), Some(12), "{}", stdout(&rich));
        assert!(stdout(&rich).contains("(Metal)"), "{}", stdout(&rich));
        assert_eq!(
            trace_text(&rich),
            r#"Error: Invariant Safe is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ pc = (p1 :> "idle" @@ p2 :> "idle" @@ p3 :> "idle")
/\ queue = <<>>
/\ msgs = {}
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ seen = <<FALSE, FALSE>>
/\ pair = <<0, "x">>
/\ trail = <<>>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})

State 2: <Enqueue(p1)>
/\ pc = (p1 :> "wait" @@ p2 :> "idle" @@ p3 :> "idle")
/\ queue = <<p1>>
/\ msgs = {}
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ seen = <<TRUE, FALSE>>
/\ pair = <<0, "x">>
/\ trail = <<>>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})

State 3: <Enqueue(p2)>
/\ pc = (p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "idle")
/\ queue = <<p1, p2>>
/\ msgs = {}
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ seen = <<TRUE, FALSE>>
/\ pair = <<0, "x">>
/\ trail = <<>>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})

State 4: <Enqueue(p3)>
/\ pc = (p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ msgs = {}
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ seen = <<TRUE, FALSE>>
/\ pair = <<0, "x">>
/\ trail = <<>>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})

State 5: <Send(p1,0)>
/\ pc = (p1 :> "done" @@ p2 :> "wait" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ msgs = {[from |-> p1, val |-> 0]}
/\ info = [count |-> 1, last |-> p1, ok |-> TRUE]
/\ seen = <<TRUE, TRUE>>
/\ pair = <<0, "x">>
/\ trail = <<[n |-> 0, who |-> p1]>>
/\ hist = (p1 :> {0, 7} @@ p2 :> {} @@ p3 :> {})

State 6: <Send(p2,0)>
/\ pc = (p1 :> "done" @@ p2 :> "done" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ msgs = {[from |-> p1, val |-> 0], [from |-> p2, val |-> 1]}
/\ info = [count |-> 2, last |-> p2, ok |-> TRUE]
/\ seen = <<TRUE, FALSE>>
/\ pair = <<0, "x">>
/\ trail = <<[n |-> 0, who |-> p1], [n |-> 0, who |-> p2]>>
/\ hist = (p1 :> {0, 7} @@ p2 :> {1, 7} @@ p3 :> {})
"#
        );

        let dead = run_without_rust(
            dir.path(),
            &[
                "check",
                "specs/regress/TraceDeadlock.tla",
                "--gpu",
                "--json",
            ],
        );
        assert_eq!(dead.status.code(), Some(11), "{}", stdout(&dead));
        let v = json(&dead);
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["result"], "deadlock");
        assert!(v["cache"].is_null(), "{v}");
        assert_eq!(
            v["trace"],
            serde_json::json!([
                {"action": "Initial predicate", "state": 1,
                 "tla": {"owner": "[a |-> None, b |-> None]", "pc": "(P :> 0 @@ Q :> 0)"},
                 "vars": {"owner": {"a": "None", "b": "None"}, "pc": {"P": 0, "Q": 0}}},
                {"action": "Acquire(P)", "slot": 1, "state": 2,
                 "tla": {"owner": "[a |-> P, b |-> None]", "pc": "(P :> 1 @@ Q :> 0)"},
                 "vars": {"owner": {"a": "P", "b": "None"}, "pc": {"P": 1, "Q": 0}}},
                {"action": "Acquire(Q)", "slot": 4, "state": 3,
                 "tla": {"owner": "[a |-> P, b |-> Q]", "pc": "(P :> 1 @@ Q :> 1)"},
                 "vars": {"owner": {"a": "P", "b": "Q"}, "pc": {"P": 1, "Q": 1}}}
            ]),
            "{v}"
        );

        // an error evaluating an invariant, on a lone variable
        let eval = run_without_rust(
            dir.path(),
            &[
                "check",
                "specs/regress/ChooseNone.tla",
                "specs/regress/ChooseNoneInv.cfg",
                "--gpu",
            ],
        );
        assert_eq!(eval.status.code(), Some(76), "{}", stdout(&eval));
        assert_eq!(
            trace_text(&eval),
            "Error: Evaluating invariant InvNone failed.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\nhint: TLC reports an error evaluating this invariant too, such as a failed Assert or a function applied outside its domain\n"
        );

        let logged = std::fs::read_to_string(&calls).unwrap_or_default();
        assert!(
            logged.is_empty(),
            "warpspec ran the Rust toolchain:\n{logged}"
        );
    }

    #[test]
    fn gpu_trace_limit_counts_every_copy_of_a_successor() {
        // TLC counts x' = 1 once for each i, so the level holds three successors before
        // they are deduplicated, and the CPU runner needs a limit of 3 to keep them
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(
            dir.path().join("Repeats.tla"),
            "---- MODULE Repeats ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == (\\E i \\in 1..3 : i > x) /\\ x' = 1\nInv == x = 0\n====\n",
        )
        .expect("write spec");
        std::fs::write(
            dir.path().join("Repeats.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write cfg");
        let spec = dir.path().join("Repeats.tla");
        let spec = spec.to_str().expect("utf-8 temp dir");

        let short = run(&["check", spec, "--gpu", "--json", "--trace-limit", "2"]);
        assert_eq!(short.status.code(), Some(12), "{}", stdout(&short));
        let v = json(&short);
        assert_eq!(v["backend"], "metal");
        assert!(v["trace"].is_null(), "{v}");
        assert!(
            v["notes"].as_array().expect("notes").contains(&Value::from(
                "no counterexample trace: the trace search passed --trace-limit (2 states); rerun with a higher --trace-limit, which bounds the states the trace search keeps"
            )),
            "{v}"
        );

        let enough = run(&["check", spec, "--gpu", "--json", "--trace-limit", "3"]);
        assert_eq!(enough.status.code(), Some(12), "{}", stdout(&enough));
        let v = json(&enough);
        let steps = v["trace"].as_array().expect("trace");
        assert_eq!(steps.len(), 2, "{v}");
        assert_eq!(steps[1]["vars"]["x"], 1, "{v}");
    }

    #[test]
    fn a_layout_the_gpu_cannot_decode_still_checks_on_metal() {
        let dir = tempfile::tempdir().expect("temp dir");
        let spec = long_seq_spec(dir.path());
        let spec = spec.to_str().expect("utf-8 temp dir");
        let note = "no counterexample trace: the GPU cannot decode this model's states (variable x: a sequence of up to 65537 elements, past the 65536 a state can hold); rerun with --cpu for the CPU runner's trace";

        let traced = run(&["check", spec, "--gpu", "--json"]);
        assert_eq!(traced.status.code(), Some(12), "{}", stdout(&traced));
        let v = json(&traced);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert!(v["trace"].is_null(), "{v}");
        assert!(
            v["notes"]
                .as_array()
                .expect("notes")
                .contains(&Value::from(note)),
            "{v}"
        );

        let untraced = run(&["check", spec, "--gpu", "--json", "--no-trace"]);
        assert_eq!(untraced.status.code(), Some(12), "{}", stdout(&untraced));
        let v = json(&untraced);
        assert_eq!(v["backend"], "metal", "{v}");
        assert!(
            !v["notes"].as_array().into_iter().flatten().any(|n| n
                .as_str()
                .is_some_and(|n| n.starts_with("no counterexample trace"))),
            "{v}"
        );
    }

    #[test]
    fn full_compact_set_on_metal_still_reports_the_violation() {
        // without the invariant the same search fills its set in the initial level
        let spec = "cli/tests/specs/CompactFull.tla";
        let sized = ["--gpu", "--compact", "16", "--frontier", "2^16", "--json"];
        let mut args = vec!["check", spec, "cli/tests/specs/CompactFullNoInv.cfg"];
        args.extend(sized);
        let v = json(&run(&args));
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["error"]["kind"], "capacity", "{v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .expect("message")
                .contains("compact set full at depth 0"),
            "{v}"
        );

        // with it, the violation in that level, seeded after the set filled, comes first, as
        // the plain search reports it
        let mut args = vec!["check", spec, "cli/tests/specs/CompactFull.cfg"];
        args.extend(sized);
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["violation"]["property"], "Small", "{v}");
    }

    #[test]
    fn spilled_violation_on_metal_has_its_gpu_trace() {
        // the walk fills a 16-bucket compact set long before the violation, so the search
        // reaches it only by spilling, and the GPU traces it all the same
        let dir = target().join("spill-cli-metal-trace");
        std::fs::create_dir_all(&dir).expect("spill dir");
        let spec = "cli/tests/specs/SpillTrace.tla";
        let spilled = ["--spill", dir.to_str().expect("utf-8"), "--spill-ram", "0"];
        let mut args = vec![
            "check",
            spec,
            "--gpu",
            "--compact",
            "16",
            "--frontier",
            "64",
        ];
        args.extend(spilled);
        args.push("--json");
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["violation"]["property"], "NotFar", "{v}");
        let steps = v["trace"].as_array().expect("trace array");
        assert_eq!(steps.len(), 121, "{v}");
        assert_eq!(steps[0]["vars"]["x"], 0, "{v}");
        assert_eq!(steps[120]["vars"]["x"], 60, "{v}");
        assert_eq!(steps[120]["vars"]["y"], 60, "{v}");
        assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);

        // the same set without --spill fills before the violation's level
        let full = run(&[
            "check",
            spec,
            "--gpu",
            "--compact",
            "16",
            "--frontier",
            "64",
            "--json",
        ]);
        let v = json(&full);
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["error"]["kind"], "capacity", "{v}");
    }

    #[test]
    fn deadlock_on_metal_exits_11() {
        let out = run(&[
            "check",
            "cli/tests/specs/Countdown.tla",
            "--gpu",
            "--json",
            "--no-trace",
        ]);
        assert_eq!(out.status.code(), Some(11), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["result"], "deadlock");
        assert_eq!(v["backend"], "metal");
    }

    #[test]
    fn liveness_checks_on_metal_with_a_gpu_lasso() {
        let ok = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounter.cfg",
            "--gpu",
            "--json",
        ]);
        assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
        let v = json(&ok);
        assert_eq!(v["backend"], "metal");
        assert_eq!(counts(&v), (4, 5, 4));

        // with no fairness any state may stutter forever; neither pass looks for the
        // shortest lasso, so Metal's need not be the CPU runner's, but its trace matches the
        // lengths it reports and starts at an initial state
        let fail = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounterUnfair.cfg",
            "--json",
        ]);
        assert_eq!(fail.status.code(), Some(13), "{}", stdout(&fail));
        let v = json(&fail);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["kind"], "temporal");
        assert_eq!(v["violation"]["property"], "ReachesN");
        let lasso = &v["lasso_trace"];
        let len = |k: &str| lasso[k].as_array().map_or(0, Vec::len) as u64;
        assert_eq!(
            v["violation"]["lasso"],
            serde_json::json!({"stem": len("stem"), "cycle": len("cycle")}),
            "{v}"
        );
        assert_eq!(len("cycle"), 1, "{v}");
        let first = if len("stem") > 0 {
            &lasso["stem"][0]
        } else {
            &lasso["cycle"][0]
        };
        assert_eq!(first["action"], "Initial predicate", "{v}");
        assert_eq!(first["vars"]["x"], 0, "{v}");
        assert_eq!(
            lasso["back_to"],
            serde_json::json!({"state": len("stem") + 1, "action": "Stuttering"}),
            "{v}"
        );

        let stays_low = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounterStaysLow.cfg",
            "--gpu",
        ]);
        assert_eq!(stays_low.status.code(), Some(13));
        let text = stdout(&stays_low);
        assert!(
            text.contains(concat!(
                "Error: Temporal property StaysLow was violated.\n\n",
                "Error: The following behavior constitutes a counter-example:\n\n",
                "State 1: <Initial predicate>\nx = 0\n\n",
            )),
            "{text}"
        );
        assert!(
            text.contains("State 4: <Inc>\nx = 3\n\nBack to state 1: <Reset>\n"),
            "{text}"
        );

        // an action PROPERTY fails on Metal with no runner at all
        let action = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounterAction.cfg",
            "--gpu",
            "--json",
        ]);
        assert_eq!(action.status.code(), Some(13), "{}", stdout(&action));
        let v = json(&action);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["kind"], "action");
        assert_eq!(v["violation"]["property"], "OnlyInc");

        // the CPU runner refuses --compact with the liveness pass too, so Metal stops
        let compact = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounter.cfg",
            "--compact",
            "16",
            "--json",
        ]);
        assert_eq!(compact.status.code(), Some(1), "{}", stdout(&compact));
        let v = json(&compact);
        assert_eq!(v["error"]["kind"], "usage", "{v}");
        assert!(
            v["error"]["hint"]
                .as_str()
                .expect("hint")
                .contains("--skip-liveness"),
            "{v}"
        );
    }

    /// A fixed --slots sizes the liveness recording's table too, though the safety search left
    /// it over half full
    #[test]
    fn a_fixed_slots_sizes_the_liveness_pass() {
        let out = run(&[
            "check",
            "cli/tests/specs/LiveSlots.tla",
            "cli/tests/specs/LiveSlots.cfg",
            "--gpu",
            "--slots",
            "262144",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["stats"]["distinct"], 160_000, "{v}");
        assert_eq!(v["runner"]["extra"]["liveness"]["slots"], 262_144, "{v}");
    }

    /// A safety search that fills a fixed frontier sizes no liveness pass, and the invariant it
    /// found violated is not the failure TLC reports first, so the CPU checks the model
    #[test]
    fn an_unsized_liveness_pass_goes_to_the_cpu() {
        let args = [
            "check",
            "cli/tests/specs/LiveFrontier.tla",
            "cli/tests/specs/LiveFrontier.cfg",
            "--frontier",
            "1",
            "--no-trace",
            "--json",
        ];
        let auto = run(&args);
        assert_eq!(auto.status.code(), Some(13), "{}", stdout(&auto));
        let v = json(&auto);
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(v["violation"]["kind"], "initial", "{v}");
        assert_eq!(v["violation"]["property"], "P", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
        let b = &v["gpu_ineligible"]["blockers"][0];
        assert_eq!(b["kind"], "capacity", "{v}");
        assert_eq!(b["subject"]["name"], "--frontier", "{v}");
        assert!(
            b["reason"]
                .as_str()
                .expect("reason")
                .contains("sizes the Metal liveness pass"),
            "{v}"
        );

        let gpu = run(&[&args[..], &["--gpu"]].concat());
        assert_eq!(gpu.status.code(), Some(1), "{}", stdout(&gpu));
        let v = json(&gpu);
        assert_eq!(v["error"]["kind"], "capacity", "{v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert!(
            message.starts_with("--gpu: the safety search that sizes"),
            "{v}"
        );
        let hint = v["error"]["hint"].as_str().expect("a hint");
        assert!(hint.contains("raise --frontier"), "{v}");
        assert!(hint.contains("without --frontier"), "{v}");

        // Init alone overfills the frontier, so the safety search never starts
        let init = run(&[
            "check",
            "cli/tests/specs/LiveFrontier.tla",
            "cli/tests/specs/LiveFrontierInit.cfg",
            "--frontier",
            "1",
            "--no-trace",
            "--json",
        ]);
        assert_eq!(init.status.code(), Some(13), "{}", stdout(&init));
        let v = json(&init);
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(v["violation"]["property"], "P", "{v}");
        let b = &v["gpu_ineligible"]["blockers"][0];
        assert!(
            b["hint"]
                .as_str()
                .expect("hint")
                .contains("raise --frontier to 2"),
            "{v}"
        );
    }

    #[test]
    fn a_wide_sequence_names_its_variable_and_the_bound_that_fits() {
        let auto = run(&[
            "check",
            "specs/regress/VariantMsgs.tla",
            "specs/regress/VariantMsgsTrace.cfg",
            "--json",
            "--no-trace",
        ]);
        let v = json(&auto);
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], "wide_integer",
            "{v}"
        );

        let gpu = run(&[
            "check",
            "specs/regress/VariantMsgs.tla",
            "specs/regress/VariantMsgsTrace.cfg",
            "--gpu",
            "--json",
        ]);
        assert_eq!(gpu.status.code(), Some(1), "{}", stdout(&gpu));
        let v = json(&gpu);
        assert_eq!(v["error"]["kind"], "generation", "{v}");
        let hint = v["error"]["hint"].as_str().expect("hint");
        assert!(
            hint.contains("`Len(box) <= 7`") && hint.ends_with(", or rerun with --cpu"),
            "{v}"
        );
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["subject"]["name"], "box",
            "{v}"
        );
    }

    #[test]
    fn frontier_past_metals_counts_names_the_flag() {
        // the kernels count states in uints, so these sizes are past any Mac's GPU and none
        // allocates: 2^31 candidates under --compact, 2^32 frontier states without it, and a
        // --frontier whose level table would pass u64
        let cases: [&[&str]; 4] = [
            &["--compact", "16", "--frontier", "2^31"],
            &["--compact", "16", "--frontier", "2^62"],
            &["--frontier", "2^32"],
            &["--slots", "2^20", "--frontier", "2^32"],
        ];
        for flags in cases {
            let mut args = vec!["check", "cli/tests/specs/Jugs.tla", "--gpu", "--json"];
            args.extend(flags);
            let out = run(&args);
            assert_eq!(out.status.code(), Some(1), "{flags:?}: {}", stdout(&out));
            let v = json(&out);
            let b = &v["gpu_ineligible"]["blockers"][0];
            assert_eq!(b["kind"], "capacity", "{v}");
            assert_eq!(b["subject"]["kind"], "flag", "{v}");
            assert_eq!(b["subject"]["name"], "--frontier", "{v}");
        }

        // the default backend checks it on the CPU instead, which ignores --frontier
        let out = run(&[
            "check",
            "cli/tests/specs/Jugs.tla",
            "--compact",
            "16",
            "--frontier",
            "2^62",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
    }

    /// `--simulate` walks the CPU runner's behaviors from the same seed, so the failure, its
    /// trace and the counts are the CPU's, under `--gpu` and the default backend alike
    #[test]
    fn simulate_walks_the_cpu_s_behaviors_on_metal() {
        let sim = |spec: &str, backend: &[&str], code: i32| {
            let args = [
                &["check", spec, "--simulate", "--seed", "3", "--json"][..],
                backend,
            ]
            .concat();
            let out = warpspec(&args)
                .env_remove("WARPSPEC_NO_GPU")
                .output()
                .expect("run warpspec");
            assert_eq!(
                out.status.code(),
                Some(code),
                "{backend:?}: {}",
                stdout(&out)
            );
            json(&out)
        };
        for (spec, code) in [
            ("cli/tests/specs/Jugs.tla", 12),
            ("cli/tests/specs/Countdown.tla", 11),
            // an overflow computing a successor, whose trace names the action
            ("specs/regress/TraceOverflow.tla", 75),
        ] {
            let cpu = sim(spec, &["--cpu"], code);
            for backend in [&["--gpu"][..], &[]] {
                let gpu = sim(spec, backend, code);
                assert_eq!(gpu["backend"], "metal", "{gpu}");
                assert_eq!(gpu["result"], cpu["result"], "{gpu}");
                assert_eq!(gpu["violation"], cpu["violation"], "{gpu}");
                assert_eq!(gpu["trace"], cpu["trace"], "{gpu}");
                assert_eq!(gpu["error"], cpu["error"], "{gpu}");
                assert_eq!(simulation_counts(&gpu), simulation_counts(&cpu), "{gpu}");
            }
        }
        let quiet = sim("cli/tests/specs/Jugs.tla", &["--gpu", "--no-trace"], 12);
        assert!(quiet["trace"].is_null(), "{quiet}");

        // the kernels check invariants and deadlock only, as the CPU runner does
        let live = run(&[
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounter.cfg",
            "--simulate",
            "--gpu",
            "--json",
        ]);
        assert_eq!(live.status.code(), Some(1), "{}", stdout(&live));
        let v = json(&live);
        assert_eq!(v["error"]["kind"], "usage", "{v}");
        assert!(
            v["error"]["hint"]
                .as_str()
                .expect("hint")
                .contains("--skip-liveness"),
            "{v}"
        );
    }
}

#[test]
fn second_run_reuses_the_cached_rustc_runner() {
    // a constant no other run used, so the first check must compile; the search itself
    // stays four states long whatever the constant
    let dir = tempfile::tempdir().expect("temp dir");
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos()
        % 1_000_000_000
        + 10;
    let spec = "---- MODULE Countdown ----\nEXTENDS Integers\nCONSTANT N\nVARIABLE x\nTypeOK == x \\in N - 3..N\nInit == x = N\nNext == x > N - 3 /\\ x' = x - 1\n====\n";
    std::fs::write(dir.path().join("Countdown.tla"), spec).expect("write spec");
    std::fs::write(
        dir.path().join("Countdown.cfg"),
        format!("CONSTANT N = {nonce}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\n"),
    )
    .expect("write cfg");
    let spec = dir.path().join("Countdown.tla");
    let args = [
        "check",
        spec.to_str().expect("utf-8 path"),
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--json",
    ];

    let t = Instant::now();
    let cold = json(&run(&args));
    let cold_s = t.elapsed().as_secs_f64();
    let t = Instant::now();
    let warm = json(&run(&args));
    let warm_s = t.elapsed().as_secs_f64();

    assert_eq!(cold["result"], "deadlock");
    assert_eq!(warm["result"], "deadlock");
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert!(cold["timings"]["build_s"].as_f64().expect("build_s") > 0.0);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["timings"]["build_s"], 0.0);
    assert_eq!(warm["cache"]["key"], cold["cache"]["key"]);
    assert!(
        warm_s < 2.0 && warm_s < cold_s,
        "cached run took {warm_s:.2} s, cold {cold_s:.2} s"
    );
}

#[test]
fn gen_writes_the_model() {
    let dir = tempfile::tempdir().expect("temp dir");
    let out_rs = dir.path().join("jugs.rs");
    let out = warpspec(&[
        "gen",
        "cli/tests/specs/Jugs.tla",
        "cli/tests/specs/Jugs.cfg",
        out_rs.to_str().expect("utf-8 path"),
    ])
    .output()
    .expect("run warpspec gen");
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let src = std::fs::read_to_string(&out_rs).expect("generated model");
    assert!(
        src.contains("pub const INVARIANT_NAMES"),
        "no invariant table in the generated model"
    );
    assert!(src.contains("\"NotSolved\""));
}

#[test]
fn skill_example_passes_and_its_documented_bug_is_caught() {
    let out = run(&[
        "check",
        "skills/warpspec/examples/Lock.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(counts(&json(&out)), (20, 49, 5));

    // SKILL.md: without the `~lock` guard, MutualExclusion fails
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = std::fs::read_to_string(repo().join("skills/warpspec/examples/Lock.tla"))
        .expect("read Lock.tla");
    let buggy = spec.replace("              /\\ ~lock\n", "");
    assert_ne!(
        buggy, spec,
        "Lock.tla no longer has the guard SKILL.md tells readers to delete"
    );
    std::fs::write(dir.path().join("Lock.tla"), buggy).expect("write spec");
    std::fs::copy(
        repo().join("skills/warpspec/examples/Lock.cfg"),
        dir.path().join("Lock.cfg"),
    )
    .expect("copy cfg");
    let out = run(&[
        "check",
        dir.path().join("Lock.tla").to_str().expect("utf-8 path"),
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12));
    assert_eq!(json(&out)["violation"]["property"], "MutualExclusion");
}

#[test]
fn unchecked_assumption_is_reported_on_a_pass() {
    let out = run(&[
        "check",
        "cli/tests/specs/AssertAssume.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(0));
    let v = json(&out);
    assert_eq!(v["result"], "ok");
    assert_eq!(
        v["unchecked_assumptions"],
        serde_json::json!(["ASSUME 1 not checked: it raises runtime checks"])
    );

    let human = run(&["check", "cli/tests/specs/AssertAssume.tla", "--cpu"]);
    assert!(
        stdout(&human).contains(
            "Warning: ASSUME 1 not checked: it raises runtime checks. TLC evaluates every ASSUME first"
        ),
        "{}",
        stdout(&human)
    );
}

#[test]
fn usage_error_with_json_prints_one_object() {
    let out = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--json",
        "--threads",
        "0",
    ]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["result"], "stopped");
    assert_eq!(v["exit_code"], 1);
    assert_eq!(v["error"]["kind"], "usage");
    assert_eq!(v["spec"], Value::Null);
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("--threads"), "{message}");

    // the CPU driver has no frontier buffers to size
    let frontier = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--json",
        "--cpu",
        "--frontier",
        "2^20",
    ]);
    assert_eq!(frontier.status.code(), Some(1));
    let v = json(&frontier);
    assert_eq!(v["error"]["kind"], "usage");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("--frontier"), "{message}");

    // the labeled search behind --dump-dot and --coverage is a breadth-first search on the
    // CPU with its own visited set, which stops at the first violation, saves no checkpoint
    // and has no fixed table for --slots to size
    for flags in [
        &["--dump-dot", "g.dot", "--gpu"][..],
        &["--coverage", "--gpu"],
        &["--coverage", "--compact", "2^10"],
        &["--coverage", "--continue"],
        &["--dump-dot", "g.dot", "--continue"],
        &["--coverage", "--dfid", "3"],
        &["--coverage", "--simulate"],
        &["--dump-dot", "g.dot", "--checkpoint", "ck"],
        &["--coverage", "--recover", "ck"],
        &["--coverage", "--slots", "1"],
        &["--dump-dot", "g.dot", "--slots", "2^20"],
    ] {
        let out = run(&[&["check", "cli/tests/specs/Jugs.tla", "--json"][..], flags].concat());
        assert_eq!(out.status.code(), Some(1), "{flags:?}");
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "usage", "{flags:?}");
        let message = v["error"]["message"].as_str().expect("a message");
        let other = flags.iter().rfind(|f| f.starts_with("--")).expect("a flag");
        assert!(message.contains(other), "{flags:?}: {message}");
    }
}

#[test]
fn relative_generator_path_survives_the_spec_directory() {
    let gen_path = generator();
    let out = warpspec(&["check", "--cpu", "--json"])
        .arg(repo().join("cli/tests/specs/Countdown.tla"))
        .env(
            "WARPSPEC_GEN",
            Path::new(".").join(gen_path.file_name().expect("a name")),
        )
        .current_dir(gen_path.parent().expect("a directory"))
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(11), "{}", stdout(&out));
    assert_eq!(json(&out)["result"], "deadlock");
}

/// A cargo config's build.target moves the runner under target/<triple>/, which must not
/// leave warpspec copying a missing or stale binary
#[test]
fn cargo_build_target_config_still_runs_this_spec() {
    let host = Command::new("rustc")
        .arg("-vV")
        .output()
        .expect("run rustc -vV");
    let host = String::from_utf8_lossy(&host.stdout)
        .lines()
        .find_map(|l| l.strip_prefix("host: ").map(str::to_string))
        .expect("rustc reports its host");
    let cache = target().join("cli-test-cache-build-target");
    // the cache outlives the test, and another warpspec build left its own target directory
    match std::fs::remove_dir_all(cache.join("targets")) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("clear targets/: {e}"),
        _ => {}
    }
    std::fs::create_dir_all(cache.join(".cargo")).expect("create the cache's .cargo");
    std::fs::write(
        cache.join(".cargo/config.toml"),
        format!("[build]\ntarget = \"{host}\"\n"),
    )
    .expect("write the cargo config");

    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "cli/tests/specs/Jugs.tla",
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
            "--no-cache",
        ])
        .arg("--cache-dir")
        .arg(&cache)
        .env("WARPSPEC_GEN", generator())
        .env_remove("WARPSPEC_CACHE_DIR")
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    assert_eq!(json(&out)["violation"]["property"], "NotSolved");
    // one runtime, so one target directory, keyed by its hash
    let targets: Vec<PathBuf> = std::fs::read_dir(cache.join("targets"))
        .expect("read targets/")
        .map(|e| e.expect("directory entry").path())
        .collect();
    assert_eq!(targets.len(), 1, "{targets:?}");
    assert!(
        targets[0].join(&host).join("release").is_dir(),
        "the config moved the build under targets/<hash>/{host}"
    );
}

#[test]
fn violation_prints_counterexample_trace_and_no_trace_omits_it() {
    let human = run(&["check", "cli/tests/specs/Jugs.tla", "--cpu"]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(12), "{text}");
    assert!(
        text.contains("Error: Invariant NotSolved is violated."),
        "{text}"
    );
    assert!(text.contains("State 1: <Initial predicate>"), "{text}");
    assert!(text.contains("big = 4"), "{text}");

    let with_trace = run(&["check", "cli/tests/specs/Jugs.tla", "--cpu", "--json"]);
    assert_eq!(with_trace.status.code(), Some(12));
    let v = json(&with_trace);
    let steps = v["trace"].as_array().expect("trace array");
    assert_eq!(steps.len(), 7, "{v}");
    assert_eq!(steps[6]["vars"]["big"], 4, "{v}");

    let without_trace = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--cpu",
        "--json",
        "--no-trace",
    ]);
    assert_eq!(without_trace.status.code(), Some(12));
    assert!(json(&without_trace)["trace"].is_null());
}

#[test]
fn liveness_and_action_properties_check_with_tlc_exit_codes() {
    let ok = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(ok.status.code(), Some(0), "{}", stdout(&ok));
    assert_eq!(json(&ok)["result"], "ok");

    let live_fail = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterUnfair.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(live_fail.status.code(), Some(13), "{}", stdout(&live_fail));
    let v = json(&live_fail);
    assert_eq!(v["result"], "violation");
    assert_eq!(v["violation"]["kind"], "temporal");
    assert_eq!(v["violation"]["property"], "ReachesN");
    // with no fairness x may stutter at 0 forever, the shortest lasso; TLC's search
    // prints a longer one that climbs to 2 first
    assert_eq!(
        v["violation"]["lasso"],
        serde_json::json!({"stem": 0, "cycle": 1})
    );
    let lasso = &v["lasso_trace"];
    assert_eq!(lasso["stem"].as_array().map(Vec::len), Some(0), "{v}");
    assert_eq!(lasso["cycle"][0]["vars"]["x"], 0);
    assert_eq!(
        lasso["back_to"],
        serde_json::json!({"state": 1, "action": "Stuttering"})
    );
    assert!(v["trace"].is_null());

    let stays_low = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterStaysLow.cfg",
        "--cpu",
    ]);
    assert_eq!(stays_low.status.code(), Some(13));
    let text = stdout(&stays_low);
    assert!(
        text.contains(concat!(
            "Error: Temporal property StaysLow was violated.\n\n",
            "Error: The following behavior constitutes a counter-example:\n\n",
            "State 1: <Initial predicate>\nx = 0\n\n",
        )),
        "{text}"
    );
    assert!(
        text.contains("State 4: <Inc>\nx = 3\n\nBack to state 1: <Reset>\n"),
        "{text}"
    );
    let quiet = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterStaysLow.cfg",
        "--cpu",
        "--json",
        "--no-trace",
    ]);
    assert_eq!(quiet.status.code(), Some(13));
    let v = json(&quiet);
    assert!(v["lasso_trace"].is_null(), "{v}");
    assert_eq!(
        v["violation"]["lasso"],
        serde_json::json!({"stem": 0, "cycle": 4})
    );

    let act_fail = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterAction.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(act_fail.status.code(), Some(13), "{}", stdout(&act_fail));
    let v = json(&act_fail);
    assert_eq!(v["result"], "violation");
    assert_eq!(v["violation"]["kind"], "action");
    assert_eq!(v["violation"]["property"], "OnlyInc");
}

/// SYMMETRY over sequences, functions and variant records holding model values counts as TLC
/// does, and refuses a value whose image leaves its type. Temporal PROPERTIES under SYMMETRY are
/// checked over every state, reaching the verdict and lasso the spec has without SYMMETRY
#[test]
fn symmetry_nested_values_and_liveness_match_tlc() {
    const NOTE: &str = "the liveness check ignores SYMMETRY and searches every state";
    let notes = |v: &Value| v["notes"].to_string();
    let check = |spec: &str, cfg: &str| {
        run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            &format!("specs/regress/{cfg}.cfg"),
            "--cpu",
            "--json",
        ])
    };
    let check_on = |spec: &str, cfg: &str, backend: &str| {
        run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            &format!("specs/regress/{cfg}.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
    };
    // TLC's counts, on each CPU backend, the zero-rustc ones lowering `canon`'s tables
    for (spec, want) in [
        ("SymSeqRec", (62, 131, 10)),
        ("SymNested", (1648, 4074, 18)),
        ("SymVariant", (16, 30, 6)),
        ("SymAcross", (24, 93, 2)),
        ("SymZeroWidth", (2, 3, 2)),
        ("SymShapes", (131, 17031, 3)),
        ("SymShapeSet", (131, 17031, 3)),
        ("SymEmptySeq", (1, 4, 1)),
    ] {
        for backend in ["jit", "c", "rustc"] {
            let o = run(&[
                "check",
                &format!("specs/regress/{spec}.tla"),
                &format!("specs/regress/{spec}.cfg"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&o);
            assert_eq!(o.status.code(), Some(0), "{spec} {backend}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{spec}: {v}");
            assert_eq!(counts(&v), want, "{spec} {backend}");
        }
    }

    // swapping a and b takes the marker field outside {a}, where TLC counts 3 states
    let singleton = check("SymSingleton", "SymSingleton");
    assert_eq!(singleton.status.code(), Some(1), "{}", stdout(&singleton));
    let msg = |o: &Output| json(o)["error"]["message"].to_string();
    assert!(
        msg(&singleton).contains("q.marker: holds a but not its symmetric image b"),
        "{}",
        stdout(&singleton)
    );

    // initial-state, [][A]_v and []P properties: the reduced search checks them, as TLC's does
    let safety = check("SymLive", "SymLiveSafety");
    assert_eq!(safety.status.code(), Some(0), "{}", stdout(&safety));
    let v = json(&safety);
    assert_eq!(counts(&v), (9, 17, 6));
    assert!(!notes(&v).contains(NOTE), "{v}");

    // temporal PROPERTIES are checked over every state: the verdict and the lasso are the
    // spec's without SYMMETRY (TLC's under SYMMETRY differ for SymEdges, SymFairExit and
    // SymMutexSFStarve), and the counts the reduced search's, as TLC's are, on each CPU backend
    let dir = target().join(format!("cli-test-sym-live-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create the cfg dir");
    for (spec, cfg, want, reduced) in [
        ("SymLive", "SymLiveLive", None, Some((9, 17, 6))),
        ("SymLive", "SymLiveFail", Some("NeverAllDone"), None),
        ("SymMutex", "SymMutexWFSome", None, Some((21, 55, 11))),
        ("SymMutex", "SymMutexWFFreed", None, Some((21, 55, 11))),
        ("SymMutex", "SymMutexWFStarve", Some("Starve"), None),
        ("SymMutex", "SymMutexSFStarve", None, Some((21, 55, 11))),
        ("SymMutex", "SymMutexSFServed", Some("ServedCycles"), None),
        ("SymEdges", "SymEdges", Some("Prop"), None),
        ("SymTableau", "SymTableau", Some("Prop"), None),
        ("SymFairExit", "SymFairExit", None, Some((4, 8, 3))),
        ("SymReplay", "SymReplay", Some("Prop"), None),
        ("SymTwist", "SymTwist", Some("Prop"), None),
    ] {
        let text =
            std::fs::read_to_string(repo().join(format!("specs/regress/{cfg}.cfg"))).expect("cfg");
        assert!(text.contains("SYMMETRY"), "{cfg}");
        let plain = dir.join(format!("{cfg}.cfg"));
        let without: String = text
            .lines()
            .filter(|l| !l.starts_with("SYMMETRY"))
            .map(|l| format!("{l}\n"))
            .collect();
        std::fs::write(&plain, without).expect("write the cfg");
        let concrete = run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            plain.to_str().expect("utf-8"),
            "--cpu",
            "--json",
        ]);
        let vc = json(&concrete);
        for backend in ["jit", "c", "rustc"] {
            let sym = check_on(spec, cfg, backend);
            let vs = json(&sym);
            assert_eq!(vs["cpu_backend"], backend, "{cfg}: {vs}");
            assert!(notes(&vs).contains(NOTE), "{cfg} {backend}: {vs}");
            match want {
                Some(prop) => {
                    assert_eq!(sym.status.code(), Some(13), "{cfg} {backend}: {vs}");
                    assert_eq!(vs["violation"]["property"], prop, "{cfg} {backend}: {vs}");
                    // the same behavior, state by state, as without SYMMETRY
                    assert!(
                        vs["lasso_trace"]["cycle"]
                            .as_array()
                            .is_some_and(|c| !c.is_empty()),
                        "{cfg} {backend}: {vs}"
                    );
                    assert_eq!(vs["lasso_trace"], vc["lasso_trace"], "{cfg} {backend}");
                }
                None => {
                    assert_eq!(sym.status.code(), Some(0), "{cfg} {backend}: {vs}");
                    assert_eq!(Some(counts(&vs)), reduced, "{cfg} {backend}");
                }
            }
            assert_eq!(
                sym.status.code(),
                concrete.status.code(),
                "{cfg} {backend}: {vc}"
            );
        }
    }

    // InvA and InitA hold on x = a, the state of its orbit TLC keeps, and fail on x = b, which
    // only the search over every state meets: that search reports Live alone, as TLC does.
    // In SymInitError and SymActError the initial and [][A]_v properties raise an error there,
    // so that search must not evaluate them at all
    for spec in ["SymMixed", "SymInitError", "SymActError"] {
        for backend in ["jit", "c", "rustc"] {
            let o = check_on(spec, spec, backend);
            let v = json(&o);
            assert_eq!(o.status.code(), Some(13), "{spec} {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Live", "{spec} {backend}: {v}");
            let lasso = &v["lasso_trace"];
            assert_eq!(
                lasso["stem"],
                serde_json::json!([]),
                "{spec} {backend}: {v}"
            );
            assert_eq!(lasso["cycle"][0]["vars"]["x"], "a", "{spec} {backend}: {v}");
            assert_eq!(
                lasso["back_to"],
                serde_json::json!({"state": 1, "action": "Stuttering"}),
                "{spec} {backend}"
            );
        }
    }

    // SymTwist's cycle goes through both states of an orbit before it closes
    let v = json(&check("SymTwist", "SymTwist"));
    let xs: Vec<&Value> = v["lasso_trace"]["cycle"]
        .as_array()
        .expect("a cycle")
        .iter()
        .map(|s| &s["vars"]["x"])
        .collect();
    assert!(
        xs.contains(&&serde_json::json!("a")) && xs.contains(&&serde_json::json!("b")),
        "{v}"
    );
    assert_eq!(v["lasso_trace"]["back_to"]["action"], "Flip", "{v}");
}

/// A generator older than the model's `SYMMETRY` constant, chosen with `WARPSPEC_GEN`, still
/// gives a model the rustc runner builds and checks: the runner takes a missing `SYMMETRY`
/// as false, which such a generator, refusing temporal PROPERTIES under SYMMETRY, means
#[cfg(unix)]
#[test]
fn a_model_without_symmetry_const_builds() {
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().expect("a temporary directory");
    let old = dir.path().join("old-gen");
    // a script is never cached as a generator, so every check runs it
    std::fs::write(
        &old,
        format!(
            "#!/bin/sh\n\"{}\" \"$@\" || exit $?\n\
             grep -q '^pub const SYMMETRY' \"$3\" || exit 97\n\
             grep -v '^pub const SYMMETRY' \"$3\" > \"$3.old\" && mv \"$3.old\" \"$3\"\n",
            generator().display()
        ),
    )
    .expect("write the stand-in generator");
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o755))
        .expect("make it executable");
    let o = warpspec(&[
        "check",
        "specs/regress/SymSeqRec.tla",
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--json",
    ])
    .env("WARPSPEC_GEN", &old)
    .output()
    .expect("run warpspec");
    let v = json(&o);
    assert_eq!(o.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (62, 131, 10), "{v}");
}

#[test]
fn liveness_action_guard_and_temporal_if_preserve_eval_errors() {
    let dir = target().join(format!("cli-test-live-eval-err-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp spec dir");

    // a later false guard (x' = 1 on 0 -> 0) must not hide an earlier Assert(FALSE, ...)
    let act_tla = dir.join("ActAssert.tla");
    let act_cfg = dir.join("ActAssert.cfg");
    std::fs::write(
        &act_tla,
        "\
---- MODULE ActAssert ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in 0..1
Prop == [][Assert(FALSE, \"boom\") /\\ x' = 1]_x
====
",
    )
    .expect("write ActAssert.tla");
    std::fs::write(&act_cfg, "INIT Init\nNEXT Next\nPROPERTY Prop\n").expect("write ActAssert.cfg");
    let act = run(&[
        "check",
        act_tla.to_str().unwrap(),
        act_cfg.to_str().unwrap(),
        "--cpu",
        "--json",
    ]);
    assert_eq!(act.status.code(), Some(76), "{}", stdout(&act));
    let act_v = json(&act);
    assert_eq!(act_v["result"], "error");
    assert_eq!(act_v["error"]["kind"], "evaluation");

    // folding IF Assert(FALSE, ...) THEN ... ELSE ... must not drop the failed Assert
    let if_tla = dir.join("IfAssert.tla");
    let if_cfg = dir.join("IfAssert.cfg");
    std::fs::write(
        &if_tla,
        "\
---- MODULE IfAssert ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Prop == IF Assert(FALSE, \"boom\") THEN <>(x = 0) ELSE <>(x = 1)
====
",
    )
    .expect("write IfAssert.tla");
    std::fs::write(&if_cfg, "INIT Init\nNEXT Next\nPROPERTY Prop\n").expect("write IfAssert.cfg");
    let if_out = run(&[
        "check",
        if_tla.to_str().unwrap(),
        if_cfg.to_str().unwrap(),
        "--cpu",
        "--json",
    ]);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(if_out.status.code(), Some(76), "{}", stdout(&if_out));
    let if_v = json(&if_out);
    assert_eq!(if_v["result"], "error");
    assert_eq!(if_v["error"]["kind"], "evaluation");
}

/// `--continue` against TLC's `-continue`, whose single-worker logs are in
/// `results/tlc/regress/continue_*`
mod continue_search {
    use std::collections::BTreeMap;

    use serde_json::json;

    use super::*;

    /// What a TLC log reports: its totals, how many states failed each invariant, the first
    /// trace printed for each invariant and for a deadlock as (variable, value) lists
    struct Tlc {
        generated: u64,
        distinct: u64,
        depth: u64,
        failed: BTreeMap<String, u64>,
        first: BTreeMap<String, Vec<BTreeMap<String, String>>>,
    }

    fn tlc(log: &str) -> Tlc {
        let path = repo().join("results/tlc/regress").join(log);
        let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path:?}: {e}"));
        let number = |line: &str, i: usize| -> u64 {
            line.split_whitespace()
                .nth(i)
                .and_then(|n| n.trim_end_matches('.').parse().ok())
                .unwrap_or_else(|| panic!("no number in {line:?}"))
        };
        let mut t = Tlc {
            generated: 0,
            distinct: 0,
            depth: 0,
            failed: BTreeMap::new(),
            first: BTreeMap::new(),
        };
        // the failure whose trace is being read, and its states so far
        let mut open: Option<(String, Vec<BTreeMap<String, String>>)> = None;
        let close = |open: &mut Option<(String, Vec<BTreeMap<String, String>>)>, t: &mut Tlc| {
            if let Some((what, states)) = open.take() {
                t.first.entry(what).or_insert(states);
            }
        };
        for line in text.lines() {
            if let Some(rest) = line.strip_prefix("Error: Invariant ") {
                close(&mut open, &mut t);
                let name = rest.split(' ').next().expect("a name").to_string();
                *t.failed.entry(name.clone()).or_default() += 1;
                open = Some((name, Vec::new()));
            } else if line == "Error: Deadlock reached." {
                close(&mut open, &mut t);
                open = Some(("deadlock".to_string(), Vec::new()));
            } else if line.contains("states generated, ") {
                close(&mut open, &mut t);
                t.generated = number(line, 0);
                t.distinct = number(line, 3);
            } else if line.starts_with("The depth of the complete state graph search is") {
                t.depth = number(line, 9);
            } else if let Some((_, states)) = &mut open {
                if line.starts_with("State ") {
                    states.push(BTreeMap::new());
                } else if let Some((var, val)) = line.trim_start_matches("/\\ ").split_once(" = ")
                    && let Some(s) = states.last_mut()
                {
                    s.insert(var.to_string(), val.to_string());
                }
            }
        }
        t
    }

    /// The trace of a reported failure as (variable, value) lists, values as TLC prints them
    fn steps(trace: &Value) -> Vec<BTreeMap<String, String>> {
        trace
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| {
                s["tla"]
                    .as_object()
                    .expect("TLA+ values")
                    .iter()
                    .map(|(k, v)| (k.clone(), v.as_str().expect("text").to_string()))
                    .collect()
            })
            .collect()
    }

    fn continued(args: &[&str]) -> (Output, Value) {
        let out = run(&[args, &["--cpu", "--continue", "--json"]].concat());
        let v = json(&out);
        (out, v)
    }

    #[test]
    fn every_invariant_is_reported_with_tlc_counts_and_traces() {
        // NotXTwo fails at depth 3 and SumBelowSix at depth 7, and the search carries on from
        // the states that fail: all 20 are reached, as TLC -continue reaches them
        let want = tlc("continue_grid-continue-w1.log");
        let (out, v) = continued(&["check", "cli/tests/specs/ContinueGrid.tla"]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["result"], "violation");
        assert_eq!(v["violation"]["property"], "NotXTwo");
        assert_eq!(counts(&v), (want.distinct, want.generated, want.depth));
        assert_eq!(counts(&v), (20, 32, 8));

        let found = v["violations"].as_array().expect("violations");
        let names: Vec<&str> = found
            .iter()
            .map(|f| f["name"].as_str().expect("name"))
            .collect();
        assert_eq!(names, ["NotXTwo", "SumBelowSix"]);
        for f in found {
            let name = f["name"].as_str().expect("name");
            assert_eq!(f["kind"], "invariant");
            assert_eq!(f["states"].as_u64(), Some(want.failed[name]), "{name}");
            // each shortest trace is the first one TLC prints for that invariant
            let first = &want.first[name];
            assert_eq!(f["depth"].as_u64(), Some(first.len() as u64), "{name}");
            assert_eq!(&steps(&f["trace"]), first, "{name}");
        }
        assert_eq!(v["trace"], found[0]["trace"]);

        let human = run(&[
            "check",
            "cli/tests/specs/ContinueGrid.tla",
            "--cpu",
            "--continue",
        ]);
        let text = stdout(&human);
        assert_eq!(human.status.code(), Some(12), "{text}");
        for line in [
            "Model checking completed. Found 2 kinds of error:",
            "  Invariant NotXTwo is violated in 4 states; the shortest trace has 3 states.",
            "  Invariant SumBelowSix is violated in 3 states; the shortest trace has 7 states.",
            "32 states generated, 20 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 8.",
        ] {
            assert!(text.contains(line), "{line:?} in {text}");
        }
        assert_eq!(
            text.matches("Error: The behavior up to this point is:")
                .count(),
            2
        );

        // without --continue the check stops at the first violation, and the JSON has no list
        let first = run(&[
            "check",
            "cli/tests/specs/ContinueGrid.tla",
            "--cpu",
            "--json",
        ]);
        let v = json(&first);
        assert_eq!(first.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "NotXTwo");
        assert!(v["stats"].is_null() && v.get("violations").is_none(), "{v}");
    }

    #[test]
    fn deadlock_and_invariant_are_both_reported() {
        // TLC -continue stops at its first deadlock, x = 11 at depth 2; warpspec reports it and
        // the deadlock at x = 5 too, and searches every state as TLC -continue -deadlock does
        let stops = tlc("continue_deadlock-continue-w1.log");
        let full = tlc("continue_deadlock-continue-nodeadlock-w1.log");
        let (out, v) = continued(&["check", "cli/tests/specs/ContinueDeadlock.tla"]);
        // the invariant outranks the deadlock for the exit code, as in one level of the
        // default search
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(counts(&v), (full.distinct, full.generated, full.depth));
        assert_eq!(counts(&v), (8, 8, 6));

        let found = v["violations"].as_array().expect("violations");
        assert_eq!(found.len(), 2, "{v}");
        assert_eq!(
            (&found[0]["kind"], &found[0]["name"]),
            (&json!("invariant"), &json!("NotTwo"))
        );
        assert_eq!(found[0]["states"].as_u64(), Some(stops.failed["NotTwo"]));
        assert_eq!(steps(&found[0]["trace"]), stops.first["NotTwo"]);
        assert_eq!(
            (&found[1]["kind"], &found[1]["name"]),
            (&json!("deadlock"), &Value::Null)
        );
        assert_eq!(found[1]["states"], 2);
        assert_eq!(found[1]["depth"], 2);
        assert_eq!(steps(&found[1]["trace"]), stops.first["deadlock"]);
    }

    #[test]
    fn no_violation_passes_as_without_continue() {
        let want = tlc("continue_grid_clean-continue-w1.log");
        let plain = tlc("continue_grid_clean-w1.log");
        assert_eq!(
            (want.distinct, want.generated, want.depth),
            (plain.distinct, plain.generated, plain.depth)
        );
        let args = [
            "check",
            "cli/tests/specs/ContinueGrid.tla",
            "cli/tests/specs/ContinueGridClean.cfg",
        ];
        let (out, v) = continued(&args);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["result"], "ok");
        assert_eq!(v["violations"], json!([]));
        assert_eq!(counts(&v), (want.distinct, want.generated, want.depth));

        let default = run(&[&args[..], &["--cpu", "--json"]].concat());
        let d = json(&default);
        assert_eq!(default.status.code(), Some(0), "{d}");
        assert_eq!(counts(&d), counts(&v));
        assert!(d.get("violations").is_none(), "{d}");
    }

    #[test]
    fn wide_levels_give_the_same_report_on_any_thread_count() {
        // levels of up to a few thousand states, so every worker reaches successors others
        // reach too
        let want = tlc("continue_wide-continue-w1.log");
        let report = |threads: &str| {
            let out = run(&[
                "check",
                "cli/tests/specs/ContinueWide.tla",
                "--cpu",
                "--continue",
                "--json",
                "--threads",
                threads,
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{v}");
            v
        };
        let one = report("1");
        assert_eq!(counts(&one), (want.distinct, want.generated, want.depth));
        assert_eq!(counts(&one), (32_768, 143_361, 36));
        assert!(
            one["stats"]["widest_level"].as_u64().expect("widest") > 2048,
            "{one}"
        );
        let found = one["violations"].as_array().expect("violations");
        let names: Vec<&str> = found
            .iter()
            .map(|f| f["name"].as_str().expect("name"))
            .collect();
        assert_eq!(names, ["SumNotTwo", "NotCorner"]);
        for f in found {
            let name = f["name"].as_str().expect("name");
            assert_eq!(f["states"].as_u64(), Some(want.failed[name]), "{name}");
            assert_eq!(
                f["depth"].as_u64(),
                Some(want.first[name].len() as u64),
                "{name}"
            );
        }

        let many = report("8");
        assert_eq!(counts(&many), counts(&one));
        assert_eq!(many["violations"], one["violations"]);
    }

    #[test]
    fn a_property_of_several_clauses_is_one_failure() {
        // TLC names each []P clause of Both by its location and reports 4 and 3 states; the
        // report gathers them under Both
        let want = tlc("continue_grid_property-continue-w1.log");
        let (out, v) = continued(&[
            "check",
            "cli/tests/specs/ContinueGrid.tla",
            "cli/tests/specs/ContinueGridProperty.cfg",
        ]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(counts(&v), (want.distinct, want.generated, want.depth));
        let found = v["violations"].as_array().expect("violations");
        assert_eq!(found.len(), 1, "{v}");
        assert_eq!(found[0]["name"], "Both");
        assert_eq!(
            found[0]["states"].as_u64(),
            Some(want.failed.values().sum())
        );
        assert_eq!(found[0]["states"], 7);
        assert_eq!(found[0]["depth"], 3);
        // TLC names both clauses `line ... of module ContinueGrid`, so its first trace is the
        // first state failing either one, as the report's is
        assert_eq!(steps(&found[0]["trace"]), want.first["line"]);
    }

    #[test]
    fn a_skipped_successor_is_reported_with_partial_totals() {
        // 10 \div (2 - x) fails at x = 2, where the default run stops, and the search goes on
        // to x = 3; the action that failed still counts as generated
        let (out, v) = continued(&["check", "specs/regress/GuardErr.tla"]);
        assert_eq!(out.status.code(), Some(75), "{v}");
        let found = v["violations"].as_array().expect("violations");
        assert_eq!(found.len(), 1, "{v}");
        assert_eq!(found[0]["kind"], "encoding_overflow");
        assert!(found[0]["name"].is_null(), "{v}");
        assert_eq!(
            (found[0]["states"].as_u64(), found[0]["depth"].as_u64()),
            (Some(1), Some(3))
        );
        assert_eq!(counts(&v), (4, 5, 4));
        assert!(
            v["notes"].as_array().expect("notes").iter().any(|n| n
                .as_str()
                .is_some_and(|n| n.contains("cover the states reached"))),
            "{v}"
        );

        // each message once: the human report prints them from the summary, not the runner's log
        let human = run(&["check", "specs/regress/GuardErr.tla", "--cpu", "--continue"]);
        let text = stdout(&human);
        assert_eq!(human.status.code(), Some(75), "{text}");
        assert_eq!(
            text.matches("Error: Encoding overflow").count(),
            1,
            "{text}"
        );
        let limited = run(&[
            "check",
            "cli/tests/specs/ContinueGrid.tla",
            "--cpu",
            "--continue",
            "--trace-limit",
            "2",
        ]);
        let text = stdout(&limited);
        assert_eq!(limited.status.code(), Some(12), "{text}");
        assert_eq!(
            text.matches("No counterexample trace: ").count(),
            2,
            "{text}"
        );
        assert!(!text.contains("no counterexample trace for"), "{text}");

        let (full, v) = continued(&["check", "cli/tests/specs/ContinueGrid.tla", "--slots", "2"]);
        assert_eq!(full.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "capacity");
        let hint = v["error"]["hint"].as_str().expect("hint");
        assert!(
            hint.contains("--slots") && !hint.contains("--compact"),
            "{hint}"
        );
    }

    #[test]
    fn gpu_and_compact_are_usage_errors() {
        for extra in [&["--gpu"][..], &["--compact", "1024"][..]] {
            let out = run(&[
                &[
                    "check",
                    "cli/tests/specs/ContinueGrid.tla",
                    "--continue",
                    "--json",
                ][..],
                extra,
            ]
            .concat());
            assert_eq!(out.status.code(), Some(1), "{extra:?}");
            let v = json(&out);
            assert_eq!(v["error"]["kind"], "usage", "{v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .expect("message")
                    .contains("--continue"),
                "{v}"
            );
        }
    }
}

/// A fresh directory under the target directory
fn fresh_dir(name: &str) -> PathBuf {
    let d = target().join(name);
    let _ = std::fs::remove_dir_all(&d);
    d
}

#[test]
fn checkpoint_pauses_and_recover_ends_with_tlc_counts() {
    let dir = fresh_dir("checkpoint-cli");
    let spill = target().join("checkpoint-cli-spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let (d, sp) = (dir.to_str().expect("utf-8"), spill.to_str().expect("utf-8"));
    let spec = [
        "check",
        "specs/ewd998/EWD998.tla",
        "specs/ewd998/EWD998_N3_safety.cfg",
        "--threads",
        "8",
        "--json",
    ];
    // no --cpu: a checkpointing check runs on the CPU; the testing hook pauses it at depth 30
    // as Ctrl-C would, saving the spill tier's runs to resume without --spill
    let save = [
        "--checkpoint",
        d,
        "--checkpoint-interval",
        "0",
        "--compact",
        "1024",
        "--slots",
        "2^16",
        "--spill",
        sp,
        "--spill-ram",
        "64K",
    ];
    let paused = warpspec(&[&spec[..], &save].concat())
        .env("TLAGPU_PAUSE_AT_DEPTH", "30")
        .output()
        .expect("run warpspec");
    let v = json(&paused);
    assert_eq!(paused.status.code(), Some(3), "{v}");
    assert_eq!(
        (v["result"].as_str(), v["exit_code"].as_u64()),
        (Some("paused"), Some(3))
    );
    assert_eq!(v["backend"], "cpu");
    assert_eq!(v["stats"]["depth"], 30, "{v}");
    assert_eq!(v["checkpoint"]["dir"], d, "{v}");
    assert!(dir.join("manifest.json").is_file());

    let done = run(&[&spec[..], &["--recover", d]].concat());
    let v = json(&done);
    assert_eq!(done.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
    assert_eq!(v["checkpoint"]["recovered_depth"], 30, "{v}");

    // checkpoints save the CPU search
    let gpu = run(&[
        "check",
        "specs/ewd998/EWD998.tla",
        "--gpu",
        "--checkpoint",
        d,
    ]);
    assert_eq!(gpu.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&gpu.stderr).contains("--checkpoint"),
        "{gpu:?}"
    );
    let lone = run(&[
        "check",
        "specs/ewd998/EWD998.tla",
        "--checkpoint-interval",
        "5",
    ]);
    assert_eq!(lone.status.code(), Some(1));
    // a checkpoint of another spec is refused, naming why
    let other = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--json",
        "--recover",
        d,
    ]);
    let v = json(&other);
    assert_eq!(other.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("the checkpoint is of a different model")),
        "{v}"
    );
    // the liveness pass keeps no checkpoint, so asking for one with it is a usage error
    let live_dir = fresh_dir("checkpoint-cli-live");
    let live = run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterUnfair.cfg",
        "--json",
        "--checkpoint",
        live_dir.to_str().expect("utf-8"),
    ]);
    let v = json(&live);
    assert_eq!(live.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "usage", "{v}");
}

#[test]
fn violation_after_recover_prints_the_trace_from_init() {
    let dir = fresh_dir("checkpoint-cli-jugs");
    let d = dir.to_str().expect("utf-8");
    let paused = warpspec(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--checkpoint",
        d,
        "--checkpoint-interval",
        "0",
    ])
    .env("TLAGPU_PAUSE_AT_DEPTH", "2")
    .output()
    .expect("run warpspec");
    let text = stdout(&paused);
    assert_eq!(paused.status.code(), Some(3), "{text}");
    assert!(text.contains("Paused: the search is saved"), "{text}");
    assert!(
        text.contains(&format!("Resume with: --recover {d}")),
        "{text}"
    );

    let human = run(&["check", "cli/tests/specs/Jugs.tla", "--recover", d]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(12), "{text}");
    assert!(
        text.contains("Error: Invariant NotSolved is violated."),
        "{text}"
    );
    assert!(text.contains("State 1: <Initial predicate>"), "{text}");
    let out = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--json",
        "--recover",
        d,
    ]);
    let v = json(&out);
    let steps = v["trace"].as_array().expect("trace array");
    assert_eq!(steps.len(), 7, "{v}");
    assert_eq!(steps[0]["action"], "Initial predicate", "{v}");
    assert_eq!(steps[6]["vars"]["big"], 4, "{v}");
}

#[cfg(unix)]
#[test]
fn a_signal_to_warpspec_pauses_the_check() {
    // SIGTERM as a supervisor sends it, and SIGINT as `kill -INT` sends it, to warpspec's pid
    // alone; the runner sits in its own process group, so it hears of either only from warpspec
    for sig in ["TERM", "INT"] {
        let dir = fresh_dir(&format!("checkpoint-cli-sig{sig}"));
        let mut cmd = warpspec(&[
            "check",
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
            "--threads",
            "1",
            "--json",
            "--checkpoint",
            dir.to_str().expect("utf-8"),
            "--checkpoint-interval",
            "0",
        ]);
        let child = cmd
            .env_remove("TLAGPU_PAUSE_AT_DEPTH")
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("run warpspec");
        let start = Instant::now();
        while !dir.join("manifest.json").exists() {
            assert!(start.elapsed().as_secs() < 600, "no checkpoint appeared");
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        let sent = Command::new("kill")
            .args([format!("-{sig}"), child.id().to_string()])
            .status()
            .expect("run kill");
        assert!(sent.success());
        let out = child.wait_with_output().expect("wait for warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(3), "SIG{sig}: {v}");
        assert_eq!(v["result"], "paused", "SIG{sig}: {v}");
        assert!(
            v["stats"]["depth"].as_u64().is_some_and(|d| d < 59),
            "SIG{sig}: {v}"
        );
    }
}

/// A `--simulate` run's counts, without the timings that differ from run to run
fn simulation_counts(v: &Value) -> Value {
    let mut s = v["simulation"].clone();
    let o = s.as_object_mut().expect("a simulation object");
    o.remove("seconds");
    o.remove("states_per_s");
    s
}

#[test]
fn simulate_finds_the_same_violation_on_any_thread_count() {
    let sim = |threads: &str| {
        let out = run(&[
            "check",
            "cli/tests/specs/Jugs.tla",
            "--simulate",
            "--seed",
            "3",
            "--threads",
            threads,
            "--cpu",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
        json(&out)
    };
    let one = sim("1");
    let four = sim("4");
    assert_eq!(one["result"], "violation");
    assert_eq!(one["mode"], "simulate");
    assert_eq!(one["violation"]["property"], "NotSolved");
    assert_eq!(one["backend"], "cpu");
    assert!(one["stats"].is_null(), "{one}");
    let s = &one["simulation"];
    assert_eq!(
        (&s["seed"], &s["traces"], &s["depth"]),
        (
            &serde_json::json!(3),
            &serde_json::json!(10_000),
            &serde_json::json!(100)
        )
    );
    let failing = s["failing_trace"].as_u64().expect("the failing behavior");
    assert_eq!(s["traces_completed"].as_u64(), Some(failing), "{s}");
    assert!(s["states_generated"].as_u64().expect("states") > 0, "{s}");
    let steps = one["trace"].as_array().expect("the behavior's states");
    assert!(steps.len() as u64 <= 101, "{one}");
    assert_eq!(steps[0]["action"], "Initial predicate");
    assert_eq!(
        steps.last().expect("a last state")["vars"]["big"],
        4,
        "{one}"
    );
    // the seed alone fixes the behaviors, the failure and the counts
    assert_eq!(one["trace"], four["trace"]);
    assert_eq!(simulation_counts(&one), simulation_counts(&four));

    let human = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--simulate",
        "--seed",
        "3",
        "--cpu",
    ]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(12), "{text}");
    assert!(
        text.contains("simulating Jugs.tla with Jugs.cfg on the CPU"),
        "{text}"
    );
    assert!(
        text.contains("Error: Invariant NotSolved is violated."),
        "{text}"
    );
    assert!(
        text.contains(&format!("State {}: <", steps.len())),
        "{text}"
    );
    assert!(
        text.contains("rerun with --seed 3 to reproduce it"),
        "{text}"
    );

    let quiet = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--simulate",
        "--seed",
        "3",
        "--cpu",
        "--no-trace",
        "--json",
    ]);
    assert_eq!(quiet.status.code(), Some(12));
    let v = json(&quiet);
    assert!(v["trace"].is_null(), "{v}");
    assert_eq!(simulation_counts(&v), simulation_counts(&one));
}

#[test]
fn simulate_deadlock_exits_11_with_its_path() {
    let out = run(&[
        "check",
        "cli/tests/specs/Countdown.tla",
        "--simulate",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(11), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "deadlock");
    let xs: Vec<Option<u64>> = v["trace"]
        .as_array()
        .expect("the behavior's states")
        .iter()
        .map(|s| s["vars"]["x"].as_u64())
        .collect();
    assert_eq!(xs, [Some(3), Some(2), Some(1), Some(0)]);
    // a random seed is reported, to repeat the run
    assert!(
        v["simulation"]["seed"]
            .as_u64()
            .is_some_and(|s| s < 1 << 53),
        "{v}"
    );
    assert_eq!(v["simulation"]["failing_trace"], 0);
}

#[test]
fn simulate_safe_spec_walks_every_trace() {
    let args = [
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        "--simulate",
        "--skip-liveness",
        "--num-traces",
        "500",
        "--depth",
        "20",
        "--seed",
        "11",
        "--cpu",
    ];
    let out = run(&[&args[..], &["--json"]].concat());
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "ok");
    let s = &v["simulation"];
    assert_eq!(s["traces_completed"], 500, "{v}");
    assert!(s["failing_trace"].is_null());
    assert!(
        s["states_generated"].as_u64().expect("states") >= 500,
        "{v}"
    );
    assert!(s["max_depth_reached"].as_u64().expect("depth") <= 20, "{v}");
    assert!(v["trace"].is_null() && v["violation"].is_null());

    let human = run(&args);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    assert!(
        text.contains(
            "Simulation completed. No error has been found in 500 behaviors of up to 20 steps."
        ),
        "{text}"
    );
    assert!(text.contains("rerun with --seed 11"), "{text}");
}

/// cli/tests/simulate_properties.rs checks the PROPERTIES a simulation walks
#[test]
fn simulate_refuses_search_flags() {
    let bfs_flag = run(&[
        "check",
        "cli/tests/specs/Jugs.tla",
        "--simulate",
        "--compact",
        "64",
        "--json",
    ]);
    assert_eq!(bfs_flag.status.code(), Some(1));
    let v = json(&bfs_flag);
    assert_eq!(v["error"]["kind"], "usage");
    assert_eq!(v["mode"], "simulate");

    // after `--`, `--simulate` is a spec's name, so a usage error is no simulation's
    let positional = run(&["check", "--json", "--threads", "0", "--", "--simulate"]);
    assert_eq!(positional.status.code(), Some(1));
    assert_eq!(json(&positional)["mode"], "exhaustive");
}

#[test]
fn deadlock_outranks_an_overflow_in_the_same_level() {
    // x = 0 deadlocks in the same level whose x = 1 overflows the encoding; TLC, which has no
    // encoding limit, expands x = 0 first and reports the deadlock, as warpspec does
    let spec = [
        "check",
        "cli/tests/specs/DeadlockOverflow.tla",
        "--cpu",
        "--threads",
        "1",
    ];
    let out = run(&[&spec[..], &["--json"]].concat());
    assert_eq!(out.status.code(), Some(11), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "deadlock", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{v}");
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    let text = stdout(&run(&spec));
    assert!(text.contains("Deadlock reached"), "{text}");
    assert!(!text.contains("Error: Encoding overflow"), "{text}");
}

#[test]
fn simulate_follows_tlcs_simulator_at_its_edges() {
    // an Init no state satisfies has no behavior to walk, which is no pass
    let empty = run(&[
        "check",
        "specs/regress/ParamAssume.tla",
        "specs/regress/ParamAssume.cfg",
        "--simulate",
        "--cpu",
        "--json",
    ]);
    assert_eq!(empty.status.code(), Some(1), "{}", stdout(&empty));
    let v = json(&empty);
    assert!(
        v["error"]["message"]
            .as_str()
            .expect("message")
            .contains("no initial state"),
        "{v}"
    );

    // TLC's simulator calls a state whose successors the CONSTRAINT all prunes a deadlock
    let pruned = run(&[
        "check",
        "specs/regress/Compose.tla",
        "specs/regress/Compose.cfg",
        "--simulate",
        "--seed",
        "1",
        "--num-traces",
        "2",
        "--depth",
        "20",
        "--cpu",
        "--json",
    ]);
    assert_eq!(pruned.status.code(), Some(11), "{}", stdout(&pruned));
    let v = json(&pruned);
    let last = &v["trace"]
        .as_array()
        .expect("the behavior's states")
        .last()
        .expect("a state")["vars"];
    assert_eq!(
        (&last["x"], &last["y"]),
        (&serde_json::json!(6), &serde_json::json!(3)),
        "{v}"
    );

    // a successor that fails to evaluate is no deadlock, even with no successor kept: the
    // run stops as the error, with the error's trace and not a deadlock's, as the search does
    let error = |json: bool| {
        let base = [
            "check",
            "specs/regress/ConstraintErrorOrder.tla",
            "--simulate",
            "--seed",
            "1",
            "--cpu",
        ];
        run(&[&base[..], if json { &["--json"][..] } else { &[] }].concat())
    };
    let out = error(true);
    assert_eq!(out.status.code(), Some(75), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "error");
    assert_eq!(v["error"]["kind"], "encoding_overflow");
    assert_eq!(v["error"]["action"], "Next", "{v}");
    assert_eq!(
        v["trace"][0]["vars"],
        serde_json::json!({"x": 1, "y": 0}),
        "{v}"
    );
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{v}");
    let text = stdout(&error(false));
    assert!(!text.contains("Deadlock"), "{text}");
    assert!(
        text.contains("Error: Encoding overflow computing a successor of state 1 with action Next"),
        "{text}"
    );

    // an error evaluating an invariant prints the behavior that leads to it
    let eval = run(&[
        "check",
        "specs/regress/SearchOrder.tla",
        "specs/regress/SearchOrderEmptyBound.cfg",
        "--simulate",
        "--seed",
        "1",
        "--cpu",
    ]);
    let text = stdout(&eval);
    assert_eq!(eval.status.code(), Some(76), "{text}");
    assert_eq!(
        text.matches("Evaluating invariant InvEmptyBound failed")
            .count(),
        1,
        "{text}"
    );
    assert!(
        text.contains("State 1: <Initial predicate>\nx = 0"),
        "{text}"
    );
}

/// Every file under `dir`, recursively
#[cfg(unix)]
fn files_under(dir: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).expect("read cache directory") {
            let path = entry.expect("directory entry").path();
            if path.is_dir() {
                stack.push(path);
            } else {
                found.push(path);
            }
        }
    }
    found
}

// shell-script stand-ins for the tools
#[cfg(unix)]
#[test]
fn cpu_checks_never_touch_the_gpu_toolchain() {
    use std::os::unix::fs::PermissionsExt;

    // GPU tools first on PATH that record any call and fail, a rustc that does the same for
    // the toolchain the kernels pin and runs the real one otherwise, and an arch
    // that would otherwise make a GPU build go ahead without probing a GPU. The directory
    // sits in the target directory, so the nested cargo build stays on its disk
    let dir = tempfile::tempdir_in(target()).expect("temp dir");
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).expect("create bin");
    let calls = dir.path().join("gpu-calls");
    let real_rustc = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .map(|d| d.join("rustc"))
        .find(|p| p.is_file())
        .expect("rustc on PATH");
    let pins = std::fs::read_to_string(repo().join("kernels/rust-toolchain.toml"))
        .expect("read kernels/rust-toolchain.toml");
    let gpu_toolchain = pins
        .lines()
        .find_map(|l| l.trim().strip_prefix("channel = "))
        .map(|v| v.trim_matches('"'))
        .expect("a channel in kernels/rust-toolchain.toml");
    let rustc = format!(
        "case \"$1\" in +{gpu_toolchain}) echo rustc \"$@\" >> '{}'; exit 1;; esac\nexec '{}' \"$@\"\n",
        calls.display(),
        real_rustc.display()
    );
    for (tool, body) in [
        ("cargo-oxide", None),
        ("nvidia-smi", None),
        ("nvcc", None),
        ("rustc", Some(rustc)),
    ] {
        let script = bin.join(tool);
        let body = body
            .unwrap_or_else(|| format!("echo {tool} \"$@\" >> '{}'\nexit 1\n", calls.display()));
        std::fs::write(&script, format!("#!/bin/sh\n{body}")).expect("write fake tool");
        std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755))
            .expect("chmod fake tool");
    }
    let path = std::env::join_paths(std::iter::once(bin).chain(std::env::split_paths(
        &std::env::var_os("PATH").unwrap_or_default(),
    )))
    .expect("PATH");
    // a fresh cache, so the check writes the runtime sources and compiles the host library
    // from nothing
    let cache = dir.path().join("cache");
    let check = |extra: &[&str], arch: Option<&str>| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["check", "cli/tests/specs/Jugs.tla", "--json", "--no-trace"])
            .args(extra)
            .arg("--cache-dir")
            .arg(&cache)
            .current_dir(repo())
            .env("WARPSPEC_GEN", generator())
            .env_remove("WARPSPEC_CACHE_DIR")
            .env("PATH", &path)
            .env_remove("WARPSPEC_NO_GPU");
        match arch {
            Some(a) => cmd.env("WARPSPEC_ARCH", a),
            None => cmd.env_remove("WARPSPEC_ARCH"),
        };
        json(&cmd.output().expect("run warpspec"))
    };

    // without an arch, a GPU probe would run the fake nvidia-smi
    let probe = check(&["--cpu"], None);
    assert_eq!(probe["backend"], "cpu", "{probe}");
    assert_eq!(probe["result"], "violation", "{probe}");
    assert_eq!(probe["cache"]["hit"], false, "{probe}");
    let cpu = check(&["--cpu"], Some("sm_120"));
    assert_eq!(cpu["backend"], "cpu", "{cpu}");
    assert_eq!(cpu["result"], "violation", "{cpu}");
    assert_eq!(cpu["violation"]["property"], "NotSolved", "{cpu}");
    assert_eq!(cpu["cache"]["hit"], true, "{cpu}");
    // without --cpu, an arch that is not a PTX target sends the check to the CPU; a Metal
    // build checks on Metal instead and never reads WARPSPEC_ARCH
    if !cfg!(all(target_os = "macos", feature = "metal")) {
        let auto = check(&[], Some("not-an-arch"));
        assert_eq!(auto["backend"], "cpu", "{auto}");
        assert_eq!(auto["result"], "violation", "{auto}");
        assert!(
            auto["notes"].to_string().contains("checking on the CPU"),
            "{auto}"
        );
    }

    assert!(
        !calls.exists(),
        "a GPU tool ran: {:?}",
        std::fs::read_to_string(&calls)
    );
    let gpu_files: Vec<_> = files_under(&cache)
        .into_iter()
        .filter(|p| {
            let p = p.strip_prefix(&cache).expect("under the cache");
            p.components().any(|c| {
                matches!(
                    c.as_os_str().to_str(),
                    Some("kernels" | "gpu-src" | "ptx-out" | "target-oxide")
                )
            }) || p.extension().is_some_and(|e| e == "ptx")
        })
        .collect();
    assert!(
        gpu_files.is_empty(),
        "GPU build files in the cache: {gpu_files:?}"
    );
}

#[test]
fn unchanged_inputs_skip_the_generator_and_a_module_edit_reruns_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let write = |name: &str, text: &str| {
        std::fs::write(dir.path().join(name), text).expect("write spec file");
    };
    write(
        "Wrap.tla",
        "---- MODULE Wrap ----\nEXTENDS Naturals, Limits\nVARIABLE x\nInit == x = 0\nNext == x' = IF x < Limit THEN x + 1 ELSE 0\n====\n",
    );
    write("Limits.tla", "---- MODULE Limits ----\nLimit == 3\n====\n");
    write("Wrap.cfg", "INIT Init\nNEXT Next\n");
    let spec = dir.path().join("Wrap.tla");
    let lib = dir.path().join("lib");
    let check_with = |extra: &[&str]| {
        let mut args = vec![
            "check",
            spec.to_str().expect("utf-8 path"),
            "--cpu",
            "--json",
        ];
        args.extend(extra);
        let v = json(&run(&args));
        assert_eq!(v["result"], "ok", "{v}");
        (
            v["cache"]["inputs_hit"].as_bool().expect("inputs_hit"),
            v["stats"]["distinct"].as_u64().expect("distinct"),
        )
    };
    let check = || check_with(&[]);

    assert_eq!(check(), (false, 4));
    assert_eq!(check(), (true, 4));
    // an edit to a module the spec extends, not to the spec, changes the model
    write("Limits.tla", "---- MODULE Limits ----\nLimit == 5\n====\n");
    assert_eq!(check(), (false, 6));
    assert_eq!(check(), (true, 6));
    // so does a module put in front of it on the search path: a spec-directory copy of a
    // module the generator has built in
    write(
        "Wrap.tla",
        "---- MODULE Wrap ----\nEXTENDS Naturals, Limits, Functions\nVARIABLE x\nInit == x = 0\nNext == x' = IF x < Limit THEN x + 1 ELSE 0\n====\n",
    );
    assert_eq!(check(), (false, 6));
    write(
        "Functions.tla",
        "---- MODULE Functions ----\nEXTENDS Naturals\nStart == 0\n====\n",
    );
    assert_eq!(check(), (false, 6));
    // and the cfg
    std::fs::remove_file(dir.path().join("Functions.tla")).expect("remove Functions.tla");
    assert_eq!(check(), (true, 6));
    write("Wrap.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    assert_eq!(check(), (false, 6));
    // and a module the spec instances from a --lib directory
    std::fs::create_dir(&lib).expect("create lib");
    let bounds = |cap: u32| {
        std::fs::write(
            lib.join("Bounds.tla"),
            format!("---- MODULE Bounds ----\nCap == {cap}\n====\n"),
        )
        .expect("write Bounds.tla")
    };
    bounds(2);
    write(
        "Wrap.tla",
        "---- MODULE Wrap ----\nEXTENDS Naturals\nVARIABLE x\nB == INSTANCE Bounds\nInit == x = 0\nNext == x' = IF x < B!Cap THEN x + 1 ELSE 0\n====\n",
    );
    let lib_arg = ["--lib", lib.to_str().expect("utf-8 path")];
    assert_eq!(check_with(&lib_arg), (false, 3));
    assert_eq!(check_with(&lib_arg), (true, 3));
    bounds(4);
    assert_eq!(check_with(&lib_arg), (false, 5));
    assert_eq!(check_with(&lib_arg), (true, 5));
    // a module name that is no file, which the generator may fail to load, turns the
    // shortcut off while it is there, whatever the extension's case
    let stray = lib.join("Stray.TLA");
    std::fs::create_dir(&stray).expect("create a directory named like a module");
    assert_eq!(check_with(&lib_arg), (false, 5));
    assert_eq!(check_with(&lib_arg), (false, 5));
    std::fs::remove_dir(&stray).expect("remove the directory");
    assert_eq!(check_with(&lib_arg), (true, 5));
}

#[test]
fn a_changed_environment_variable_reaches_ioenv_on_the_next_check() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("Env.tla"),
        "---- MODULE Env ----\nEXTENDS IOUtils, TLC\nVARIABLE x\n\
         ASSUME PrintT(IOEnv.WS_ENV_PROBE)\nASSUME PrintT(IOEnv.RUST_BACKTRACE)\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )
    .expect("write Env.tla");
    std::fs::write(dir.path().join("Env.cfg"), "INIT Init\nNEXT Next\n").expect("write Env.cfg");
    let spec = dir.path().join("Env.tla");
    let check = |value: &str| {
        let v = json(
            &warpspec(&[
                "check",
                spec.to_str().expect("utf-8 path"),
                "--cpu",
                "--json",
            ])
            .env("WS_ENV_PROBE", value)
            // warpspec quiets the generator's backtraces, but IOEnv sees the caller's
            .env("RUST_BACKTRACE", "1")
            .output()
            .expect("run warpspec"),
        );
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(v["cache"]["inputs_hit"], false, "{v}");
        v["prints"].clone()
    };
    assert_eq!(check("one"), serde_json::json!(["\"one\"", "\"1\""]));
    assert_eq!(check("two"), serde_json::json!(["\"two\"", "\"1\""]));
}

#[test]
fn prints_before_a_false_assumption_are_kept() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("Said.tla"),
        "---- MODULE Said ----\nEXTENDS TLC\nVARIABLE x\n\
         ASSUME PrintT(\"before\")\nASSUME FALSE\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )
    .expect("write Said.tla");
    std::fs::write(dir.path().join("Said.cfg"), "INIT Init\nNEXT Next\n").expect("write Said.cfg");
    let spec = dir.path().join("Said.tla");
    let check = |extra: &[&str]| {
        let mut argv = vec!["check", spec.to_str().expect("utf-8 path"), "--cpu"];
        argv.extend(extra);
        warpspec(&argv)
            .current_dir(dir.path())
            .output()
            .expect("run warpspec")
    };

    let out = check(&["--json"]);
    assert_eq!(out.status.code(), Some(10));
    let v = json(&out);
    assert_eq!(v["error"]["message"], "Error: ASSUME 2 is false.", "{v}");
    assert_eq!(v["prints"], serde_json::json!(["\"before\""]), "{v}");

    let out = check(&[]);
    assert_eq!(out.status.code(), Some(10));
    // on the same stream as a passing run's prints, as TLC does
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("\n\"before\"\n"), "{stdout}");
    // the record of what the writes replaced stays in warpspec's own scratch space
    let left: Vec<_> = std::fs::read_dir(dir.path())
        .expect("list the spec's directory")
        .map(|e| e.expect("entry").file_name())
        .collect();
    assert_eq!(left.len(), 2, "{left:?}");
}

#[test]
fn assume_effects_run_on_every_check_and_a_reached_write_stops_the_search() {
    let dir = tempfile::tempdir().expect("temp dir");
    let write = |name: &str, text: &str| {
        std::fs::write(dir.path().join(name), text).expect("write spec file");
    };
    write(
        "Effects.tla",
        "---- MODULE Effects ----\nEXTENDS Naturals, TLC, Json\nVARIABLE x\n\
         ASSUME PrintT(<<\"seed\", TLCGet(\"config\").seed>>)\n\
         ASSUME JsonSerialize(\"out.json\", <<1, 2>>)\n\
         ASSUME JsonDeserialize(\"out.json\") = <<1, 2>>\n\
         Init == x = 0\nNext == x' = (x + 1) % 4\n\
         Inv == x < 3 \\/ JsonSerialize(\"late.json\", <<x>>)\n====\n",
    );
    write("Effects.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let spec = dir.path().join("Effects.tla");
    // file names resolve against the directory warpspec runs in, as against TLC's
    let check = || {
        let out = warpspec(&[
            "check",
            spec.to_str().expect("utf-8 path"),
            "--cpu",
            "--json",
        ])
        .current_dir(dir.path())
        .output()
        .expect("run warpspec");
        (out.status.code(), json(&out))
    };

    for _ in 0..2 {
        let (code, v) = check();
        // the generation prints and writes, so it is never served from the cache
        assert_eq!(v["cache"]["inputs_hit"], false, "{v}");
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"seed\", \"0\">>"]),
            "{v}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join("out.json")).expect("out.json"),
            "[1,2]"
        );
        // the invariant's write is reached at x = 3 and stops the search there
        assert_eq!(code, Some(76), "{v}");
        assert_eq!(v["result"], "error", "{v}");
        assert!(!dir.path().join("late.json").exists());
    }
}

// shell-script stand-ins for the tools
#[cfg(unix)]
#[test]
fn a_script_generator_always_reruns() {
    use std::os::unix::fs::PermissionsExt;

    // the script's own bytes stay the same when the generator it runs changes
    let dir = tempfile::tempdir_in(target()).expect("temp dir");
    let script = dir.path().join("gen.sh");
    std::fs::write(
        &script,
        format!("#!/bin/sh\nexec '{}' \"$@\"\n", generator().display()),
    )
    .expect("write launcher");
    std::fs::set_permissions(&script, std::fs::Permissions::from_mode(0o755))
        .expect("chmod launcher");
    for _ in 0..2 {
        let v = json(
            &warpspec(&[
                "check",
                "cli/tests/specs/Jugs.tla",
                "--cpu",
                "--json",
                "--no-trace",
            ])
            .env("WARPSPEC_GEN", &script)
            .output()
            .expect("run warpspec"),
        );
        assert_eq!(v["result"], "violation", "{v}");
        assert_eq!(v["cache"]["inputs_hit"], false, "{v}");
    }
}

/// A state graph dump with each fingerprint replaced by its state's text, as the tests compare
/// two dumps: TLC picks new fingerprints each run. Panics on a line that is not part of the
/// form TLC's `-dump dot,actionlabels` writes
#[derive(Debug, PartialEq)]
struct Dot {
    /// Every state's text, sorted
    states: Vec<String>,
    initial: Vec<String>,
    /// (from, to, action) in file order
    edges: Vec<(String, String, String)>,
    /// Each `rank = same` group's states, sorted, in file order
    ranks: Vec<Vec<String>>,
}

impl Dot {
    /// TLC, as it stops at an error in a state's successors, writes that state's steps up to
    /// the error a second time, the same edges of its strict digraph; drops the second copy
    fn drop_rewritten_steps(&mut self) {
        let Some((from, _, _)) = self.edges.last() else {
            return;
        };
        let tail = self.edges.iter().rev().take_while(|e| &e.0 == from).count();
        let start = self.edges.len() - tail;
        let half = tail / 2;
        if tail % 2 == 0 && self.edges[start..start + half] == self.edges[start + half..] {
            self.edges.truncate(start + half);
        }
    }
}

fn parse_dot(text: &str) -> Dot {
    let body = text
        .strip_prefix("strict digraph DiskGraph {\nnode [shape=box,style=rounded]\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n")
        // TLC ends the file without a newline
        .and_then(|b| b.trim_end_matches('\n').strip_suffix("}\n}"))
        .unwrap_or_else(|| panic!("not a TLC-style DOT graph:\n{text}"));
    let mut label = std::collections::HashMap::new();
    let (mut initial, mut edges, mut ranks) = (Vec::new(), Vec::new(), Vec::new());
    for line in body.lines() {
        if let Some(group) = line
            .strip_prefix("{rank = same; ")
            .and_then(|l| l.strip_suffix(";}"))
        {
            ranks.push(group.split(';').map(str::to_string).collect::<Vec<_>>());
            continue;
        }
        let (head, attrs) = line
            .split_once(" [label=\"")
            .unwrap_or_else(|| panic!("not a node or an edge: {line}"));
        if let Some((from, to)) = head.split_once(" -> ") {
            let action = attrs
                .strip_suffix("\",color=\"black\",fontcolor=\"black\"];")
                .unwrap_or_else(|| panic!("edge attributes: {line}"));
            edges.push((from.to_string(), to.to_string(), action.to_string()));
            continue;
        }
        let fp: i64 = head.parse().unwrap_or_else(|_| panic!("node id: {line}"));
        let (text, init) = match attrs.strip_suffix("\",style = filled]") {
            Some(t) => (t, true),
            None => {
                let (t, tip) = attrs
                    .strip_suffix("\"];")
                    .and_then(|a| a.split_once("\",tooltip=\""))
                    .unwrap_or_else(|| panic!("node attributes: {line}"));
                assert_eq!(t, tip, "{line}");
                (t, false)
            }
        };
        // TLC's dump may list the variables in another order than the spec declares them
        let mut conjuncts: Vec<&str> = text.split("\\n").collect();
        conjuncts.sort_unstable();
        let text = conjuncts.join("\\n");
        if init {
            initial.push(text.clone());
        }
        assert!(label.insert(fp, text).is_none(), "state {fp} twice");
    }
    let name = |fp: &str| {
        label
            .get(&fp.parse::<i64>().expect("edge end"))
            .unwrap_or_else(|| panic!("edge to undeclared state {fp}"))
            .clone()
    };
    let edges = edges
        .iter()
        .map(|(a, b, l)| (name(a), name(b), l.clone()))
        .collect();
    let ranks = ranks
        .iter()
        .map(|g| {
            let mut g: Vec<String> = g.iter().map(|fp| name(fp)).collect();
            g.sort();
            g
        })
        .collect();
    let mut states: Vec<String> = label.into_values().collect();
    states.sort();
    initial.sort();
    Dot {
        states,
        initial,
        edges,
        ranks,
    }
}

/// Coverage rows as (action, distinct, generated)
fn coverage_rows(v: &Value) -> Vec<(String, u64, u64)> {
    v["coverage"]
        .as_array()
        .expect("a coverage array")
        .iter()
        .map(|r| {
            (
                r["action"].as_str().expect("action").to_string(),
                r["distinct"].as_u64().expect("distinct"),
                r["generated"].as_u64().expect("generated"),
            )
        })
        .collect()
}

#[test]
fn dump_dot_and_coverage_match_tlc() {
    struct Case {
        args: &'static [&'static str],
        /// TLC 2026.11.28's `-workers 1 -dump dot,actionlabels` of the same model
        oracle: &'static str,
        exit: i32,
        /// TLC's `-coverage` rows (distinct:generated), with an action's disjuncts summed
        /// and the successors the CONSTRAINT pruned taken out; `None` when the run stops
        /// early, where TLC's counts include its trace search
        coverage: Option<&'static [(&'static str, u64, u64)]>,
        pruned: u64,
    }
    let cases = [
        Case {
            args: &["cli/tests/specs/Jugs.tla", "cli/tests/specs/JugsTypeOK.cfg"],
            oracle: "jugs-ok",
            exit: 0,
            coverage: Some(&[
                ("Init", 1, 1),
                ("FillSmall", 3, 16),
                ("FillBig", 3, 16),
                ("EmptySmall", 2, 16),
                ("EmptyBig", 1, 16),
                ("SmallToBig", 3, 16),
                ("BigToSmall", 3, 16),
            ]),
            pruned: 0,
        },
        Case {
            // TLC: Inc 3:8, two of which the CONSTRAINT pruned; Stuck is never enabled
            args: &["cli/tests/specs/Coverage.tla"],
            oracle: "coverage",
            exit: 0,
            coverage: Some(&[
                ("Init", 1, 1),
                ("Inc", 3, 6),
                ("Dec", 0, 6),
                ("Flip", 4, 24),
                ("Wait", 0, 20),
                ("Stuck", 0, 0),
            ]),
            pruned: 2,
        },
        Case {
            // TLC lists Decide's two disjuncts apart, 7:12 and 13:54, and Init as TCInit
            args: &["corpus/examples/specifications/transaction_commit/TCommit.tla"],
            oracle: "tcommit",
            exit: 0,
            coverage: Some(&[("Init", 1, 1), ("Prepare", 13, 27), ("Decide", 20, 66)]),
            pruned: 0,
        },
        Case {
            // the dump stops after the state that violates NotSolved, as TLC's does
            args: &["cli/tests/specs/Jugs.tla"],
            oracle: "jugs-notsolved",
            exit: 12,
            coverage: None,
            pruned: 0,
        },
        Case {
            // and before the state with no successor
            args: &["cli/tests/specs/Countdown.tla"],
            oracle: "countdown",
            exit: 11,
            coverage: None,
            pruned: 0,
        },
        Case {
            // Big's step to the state that fails Small is written before Div fails to
            // evaluate, as TLC tries Big first; the run reports the violation
            args: &["cli/tests/specs/DivStep.tla"],
            oracle: "divstep",
            exit: 12,
            coverage: None,
            pruned: 0,
        },
        Case {
            // A builds x = 1 once and B, the next action, three times: each copy keeps the
            // action that built it
            args: &["cli/tests/specs/MultiLabel.tla"],
            oracle: "multilabel",
            exit: 0,
            coverage: Some(&[("Init", 1, 1), ("A", 1, 1), ("B", 0, 3)]),
            pruned: 0,
        },
        Case {
            // the CONSTRAINT prunes the initial state's only successor, and TLC still ranks it
            args: &["cli/tests/specs/OnlyPruned.tla"],
            oracle: "onlypruned",
            exit: 0,
            coverage: Some(&[("Init", 1, 1), ("Next", 0, 0)]),
            pruned: 1,
        },
        Case {
            // the first rank group holds both initial states, though only x = 1 has a successor
            args: &["cli/tests/specs/InitRank.tla"],
            oracle: "initrank",
            exit: 0,
            coverage: Some(&[("Init", 2, 2), ("Next", 1, 1)]),
            pruned: 0,
        },
        Case {
            // and when x = 0 deadlocks before x = 1 is expanded
            args: &[
                "cli/tests/specs/InitRank.tla",
                "cli/tests/specs/InitRankDead.cfg",
            ],
            oracle: "initrank-dead",
            exit: 11,
            coverage: None,
            pruned: 0,
        },
        Case {
            // TLC lists Unused, which can never be taken, at 0:0; the generated model has no
            // slot for it, so it has no row
            args: &["cli/tests/specs/MissingAction.tla"],
            oracle: "missingaction",
            exit: 0,
            coverage: Some(&[("Init", 1, 1), ("Stay", 0, 1)]),
            pruned: 0,
        },
    ];

    let dir = tempfile::tempdir().expect("temp dir");
    for c in &cases {
        let dot = dir.path().join(format!("{}.dot", c.oracle));
        let dot_arg = dot.to_str().expect("utf-8 path");
        let mut args = vec!["check"];
        args.extend(c.args);
        args.extend([
            "--threads",
            "4",
            "--coverage",
            "--dump-dot",
            dot_arg,
            "--json",
        ]);
        let out = run(&args);
        assert_eq!(out.status.code(), Some(c.exit), "{}", c.oracle);
        let v = json(&out);
        // the labeled search runs on the CPU even when a GPU is present
        assert_eq!(v["backend"], "cpu", "{}", c.oracle);

        let tlc_text =
            std::fs::read_to_string(repo().join(format!("results/tlc/dump/{}.dot", c.oracle)))
                .expect("TLC's dump");
        let ours = parse_dot(&std::fs::read_to_string(&dot).expect("the dump"));
        let tlc = parse_dot(&tlc_text);
        assert_eq!(ours, tlc, "{}", c.oracle);
        assert_eq!(v["dump_dot"]["path"], dot_arg, "{}", c.oracle);
        assert_eq!(
            v["dump_dot"]["nodes"],
            tlc.states.len() as u64,
            "{}",
            c.oracle
        );
        assert_eq!(
            v["dump_dot"]["edges"],
            tlc.edges.len() as u64,
            "{}",
            c.oracle
        );

        let rows = coverage_rows(&v);
        assert_eq!(rows[0].0, "Init", "{}", c.oracle);
        if let Some(want) = c.coverage {
            let want: Vec<(String, u64, u64)> = want
                .iter()
                .map(|&(a, d, g)| (a.to_string(), d, g))
                .collect();
            assert_eq!(rows, want, "{}", c.oracle);
            assert_eq!(v["coverage_constraint_pruned"], c.pruned, "{}", c.oracle);
            let (distinct, generated, _) = counts(&v);
            assert_eq!(rows.iter().map(|r| r.1).sum::<u64>(), distinct);
            assert_eq!(rows.iter().map(|r| r.2).sum::<u64>() + c.pruned, generated);
        } else {
            assert!(
                !v["trace"].as_array().expect("a trace").is_empty(),
                "{}",
                c.oracle
            );
        }
    }

    // a violating state Next generates three times is one edge, as the dump stops at it
    let dot = dir.path().join("repeat.dot");
    let dot_arg = dot.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "cli/tests/specs/RepeatBad.tla",
        "--coverage",
        "--dump-dot",
        dot_arg,
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12));
    let v = json(&out);
    assert_eq!(coverage_rows(&v)[1], ("Next".to_string(), 1, 3));
    let g = parse_dot(&std::fs::read_to_string(&dot).expect("the dump"));
    assert_eq!(
        g.edges,
        [("x = 0".to_string(), "x = 1".to_string(), "Next".to_string())]
    );
    assert_eq!(
        (
            v["dump_dot"]["nodes"].as_u64(),
            v["dump_dot"]["edges"].as_u64()
        ),
        (Some(2), Some(1))
    );

    // the flags leave the verdict of a model with liveness PROPERTIES to the liveness pass,
    // which reports the initial state's violation before the deadlock or the failed
    // division after it, and the diagnostics stop where it stopped: before any state, as TLC
    // writes Init's states only once they all pass
    let live = dir.path().join("live.dot");
    let live_arg = live.to_str().expect("utf-8 path");
    for spec in ["LiveStop", "LiveDiv"] {
        let tla = format!("cli/tests/specs/{spec}.tla");
        for extra in [&[][..], &["--coverage", "--dump-dot", live_arg][..]] {
            let mut args = vec!["check", tla.as_str(), "--cpu", "--json"];
            args.extend(extra);
            let out = run(&args);
            assert_eq!(out.status.code(), Some(12), "{spec} {extra:?}");
            let v = json(&out);
            assert_eq!(v["violation"]["property"], "StartsHigh", "{spec} {extra:?}");
            if !extra.is_empty() {
                assert_eq!(
                    coverage_rows(&v),
                    [("Init".to_string(), 1, 1), ("Next".to_string(), 0, 0)],
                    "{spec}"
                );
                let g = parse_dot(&std::fs::read_to_string(&live).expect("the dump"));
                assert_eq!(
                    (g.states, g.edges, g.ranks),
                    (vec![], vec![], vec![]),
                    "{spec}"
                );
            }
        }
    }

    // TLC writes no state when an initial state fails an invariant or a PROPERTY's state
    // predicate, even the initial states before it that pass
    for (spec, code) in [("InvBoundInit", 12), ("InitProp", 12)] {
        let tla = format!("cli/tests/specs/{spec}.tla");
        let out = run(&[
            "check",
            tla.as_str(),
            "--cpu",
            "--dump-dot",
            live_arg,
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(code), "{spec}: {}", stdout(&out));
        let v = json(&out);
        assert_eq!(
            (
                v["dump_dot"]["nodes"].as_u64(),
                v["dump_dot"]["edges"].as_u64()
            ),
            (Some(0), Some(0)),
            "{spec}"
        );
        let g = parse_dot(&std::fs::read_to_string(&live).expect("the dump"));
        assert_eq!((g.states, g.ranks), (vec![], vec![]), "{spec}");
    }

    // an action PROPERTY's dump stops at the first step that fails it, as TLC's does, and
    // its coverage counts the whole level, as the run's totals do
    let act = dir.path().join("actfirst.dot");
    let act_arg = act.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "cli/tests/specs/ActFirst.tla",
        "--cpu",
        "--coverage",
        "--dump-dot",
        act_arg,
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["violation"]["property"], "NoStep");
    let tlc =
        std::fs::read_to_string(repo().join("results/tlc/dump/actfirst.dot")).expect("TLC's dump");
    assert_eq!(
        parse_dot(&std::fs::read_to_string(&act).expect("the dump")),
        parse_dot(&tlc)
    );
    assert_eq!(
        coverage_rows(&v),
        [("Init".to_string(), 1, 1), ("Next".to_string(), 2, 2)]
    );

    // and at the first step whose action PROPERTY fails to evaluate: A's step to x = 1, so
    // B's step from the same state is not written. TLC writes that edge twice, the same edge
    // of its strict digraph
    let act = dir.path().join("actionfail.dot");
    let act_arg = act.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "cli/tests/specs/ActionFail.tla",
        "--cpu",
        "--coverage",
        "--dump-dot",
        act_arg,
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(76), "{}", stdout(&out));
    let mut tlc = parse_dot(
        &std::fs::read_to_string(repo().join("results/tlc/dump/actionfail.dot"))
            .expect("TLC's dump"),
    );
    tlc.drop_rewritten_steps();
    let ours = parse_dot(&std::fs::read_to_string(&act).expect("the dump"));
    assert_eq!(ours, tlc);
    assert_eq!(
        ours.edges,
        [("x = 0".to_string(), "x = 1".to_string(), "A".to_string())]
    );

    // a run that ends in an error still reports what it explored: a step that fails to
    // evaluate stops LiveDiv's search before any state is new, and Prop's conjunct fails to
    // evaluate on LiveAssert's first step, x = 0 to itself, where TLC's dump stops too while
    // the counts take the whole level
    for (spec, extra, code, next, graph) in [
        ("LiveDiv", &["--skip-liveness"][..], 75, (0, 0), (1, 0)),
        ("LiveAssert", &[][..], 76, (1, 2), (1, 1)),
    ] {
        let tla = format!("cli/tests/specs/{spec}.tla");
        let mut args = vec![
            "check",
            tla.as_str(),
            "--cpu",
            "--coverage",
            "--dump-dot",
            live_arg,
            "--json",
        ];
        args.extend(extra);
        let out = run(&args);
        assert_eq!(out.status.code(), Some(code), "{spec}: {}", stdout(&out));
        let v = json(&out);
        assert_eq!(
            coverage_rows(&v),
            [
                ("Init".to_string(), 1, 1),
                ("Next".to_string(), next.0, next.1)
            ],
            "{spec}"
        );
        assert_eq!(v["coverage_constraint_pruned"], 0, "{spec}");
        assert_eq!(
            (
                v["dump_dot"]["nodes"].as_u64(),
                v["dump_dot"]["edges"].as_u64()
            ),
            (Some(graph.0), Some(graph.1)),
            "{spec}"
        );
    }

    // a successor that fails to evaluate is not one the CONSTRAINT pruned
    let out = run(&[
        "check",
        "cli/tests/specs/DivStep.tla",
        "--coverage",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["coverage_constraint_pruned"], 0);

    // the human report prints TLC's coverage lines and flags the action that did nothing
    let human = run(&["check", "cli/tests/specs/Coverage.tla", "--coverage"]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    for line in [
        "Coverage (distinct states found:states generated, per action):",
        "  <Inc>: 3:6\n",
        "  <Stuck>: 0:0  <- generated no state the CONSTRAINT kept",
        "Warning: 1 action generated no states the CONSTRAINT kept (zero coverage): Stuck.",
        "2 generated successors the CONSTRAINT pruned",
    ] {
        assert!(text.contains(line), "{line:?} in\n{text}");
    }
    assert!(!text.contains("Wrote the state graph"), "{text}");
}

#[test]
fn no_deadlock_reuses_the_cached_runner() {
    let spec = "specs/regress/TraceDeadlock.tla";
    let checked = run(&["check", spec, "--cpu", "--json"]);
    assert_eq!(checked.status.code(), Some(11));
    let checked = json(&checked);
    assert_eq!(checked["result"], "deadlock");
    let model = checked["model"].as_str().unwrap_or_default();
    assert!(model.contains("deadlock check true"), "{checked}");

    let unchecked = run(&["check", spec, "--cpu", "--json", "--no-deadlock"]);
    assert_eq!(unchecked.status.code(), Some(0), "{}", stdout(&unchecked));
    let unchecked = json(&unchecked);
    assert_eq!(unchecked["result"], "ok");
    let model = unchecked["model"].as_str().unwrap_or_default();
    assert!(
        model.contains("deadlock check false (--no-deadlock)"),
        "{unchecked}"
    );
    // the flag reaches the runner at run time, so the same binary serves both checks
    assert_eq!(unchecked["cache"]["hit"], true, "{unchecked}");
    assert_eq!(unchecked["cache"]["key"], checked["cache"]["key"]);
    // TLC v1.8.0 with CHECK_DEADLOCK FALSE: 13 distinct, 15 generated, depth 7
    assert_eq!(counts(&unchecked), (13, 15, 7));
}

#[test]
fn error_in_next_prints_its_trace_and_names_the_action() {
    let spec = "specs/regress/TraceOverflow.tla";
    let out = run(&["check", spec, "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(75));
    let v = json(&out);
    assert_eq!(v["result"], "error");
    assert_eq!(v["error"]["kind"], "encoding_overflow");
    assert_eq!(v["error"]["action"], "Div", "{v}");
    assert!(v["error"]["invariant"].is_null());
    let xs: Vec<i64> = v["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect();
    // TLC's trace for the division by zero: results/tlc/regress/trace_overflow-w1.log
    assert_eq!(xs, [0, 1, 2]);

    let human = run(&["check", spec, "--cpu"]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(75), "{text}");
    assert!(
        text.contains("Error: Encoding overflow computing a successor of state 3 with action Div.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0"),
        "{text}"
    );
    assert!(text.contains("State 3: <Inc>\nx = 2"), "{text}");
    assert!(text.contains("hint: "), "{text}");

    // --dfid and --simulate stop with the path they hold, ending at x = 2
    for mode in [
        &["--dfid", "10"][..],
        &["--simulate", "--num-traces", "50", "--seed", "3"][..],
    ] {
        let out = run(&[&["check", spec, "--cpu", "--json"][..], mode].concat());
        assert_eq!(out.status.code(), Some(75), "{mode:?}");
        let v = json(&out);
        assert_eq!(v["error"]["action"], "Div", "{mode:?}: {v}");
        let xs: Vec<i64> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["vars"]["x"].as_i64().expect("x"))
            .collect();
        assert_eq!(
            (xs.first(), xs.last()),
            (Some(&0), Some(&2)),
            "{mode:?}: {v}"
        );
    }
}

/// The pid of `parent`'s child whose command line holds `arg`, once it has one, or why it
/// has none
#[cfg(target_os = "linux")]
fn child_with_arg(
    parent: &mut std::process::Child,
    arg: &str,
    within: std::time::Duration,
) -> Result<i32, String> {
    let start = Instant::now();
    while start.elapsed() < within {
        if let Some(status) = parent.try_wait().map_err(|e| e.to_string())? {
            return Err(format!(
                "warpspec exited with {status} before starting {arg}"
            ));
        }
        for entry in std::fs::read_dir("/proc")
            .map_err(|e| e.to_string())?
            .flatten()
        {
            let Some(pid) = entry
                .file_name()
                .to_str()
                .and_then(|p| p.parse::<i32>().ok())
            else {
                continue;
            };
            let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
            // the fields after the parenthesised command name: state, then ppid
            let ppid = stat
                .rsplit_once(") ")
                .and_then(|(_, rest)| rest.split(' ').nth(1))
                .and_then(|p| p.parse::<u32>().ok());
            let cmdline = std::fs::read(format!("/proc/{pid}/cmdline")).unwrap_or_default();
            if ppid == Some(parent.id()) && cmdline.split(|&b| b == 0).any(|a| a == arg.as_bytes())
            {
                return Ok(pid);
            }
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    Err(format!("no {arg} within {within:?}"))
}

/// The state letter `/proc/<pid>/stat` gives, or none once `pid` is reaped
#[cfg(target_os = "linux")]
fn state(pid: i32) -> Option<char> {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
    stat.rsplit_once(") ")
        .and_then(|(_, rest)| rest.chars().next())
}

/// Whether `pid` has exited, reaped or not
#[cfg(target_os = "linux")]
fn gone(pid: i32) -> bool {
    matches!(state(pid), None | Some('Z' | 'X'))
}

/// Waits up to 5 s for `pid`'s state to be stopped or not, as `stopped` says
#[cfg(target_os = "linux")]
fn await_stopped(pid: i32, stopped: bool) {
    let start = Instant::now();
    while (state(pid) == Some('T')) != stopped {
        assert!(
            start.elapsed() < std::time::Duration::from_secs(5),
            "{pid} is in state {:?}, want stopped {stopped}",
            state(pid)
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// SIGKILLs a `warpspec` the test has not reaped when it panics, so a stopped one and its
/// runner do not outlive the test; the runner dies with it by its parent-death signal
#[cfg(target_os = "linux")]
struct KillOnPanic(Option<i32>);

#[cfg(target_os = "linux")]
impl Drop for KillOnPanic {
    fn drop(&mut self) {
        if let Some(pid) = self.0
            && std::thread::panicking()
        {
            // SAFETY: kill has no memory-safety preconditions
            unsafe {
                libc::kill(pid, libc::SIGKILL);
            }
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_checkpointing_spill_killed_by_a_signal_leaves_no_spill_directory() {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::Stdio;

    // a checkpointing runner pauses on SIGINT and SIGTERM, but SIGHUP and SIGQUIT kill it,
    // and warpspec removes the spill directory it leaves before dying of the signal too
    let log = target().join("checkpoint_spill_signal.log");
    for sig in [libc::SIGHUP, libc::SIGQUIT] {
        let spill = fresh_dir(&format!("checkpoint-spill-sig{sig}"));
        std::fs::create_dir_all(&spill).expect("spill dir");
        let ck = fresh_dir(&format!("checkpoint-spill-sig{sig}-ck"));
        let mut cmd = warpspec(&[
            "check",
            "cli/tests/specs/Slow.tla",
            "--cpu",
            "--threads",
            "2",
            "--compact",
            "1024",
            "--slots",
            "2^10",
            "--spill",
            spill.to_str().expect("utf-8"),
            "--spill-ram",
            "0",
            "--checkpoint",
            ck.to_str().expect("utf-8"),
        ]);
        // SIGQUIT's default also dumps core, which the test has no use for
        // SAFETY: setrlimit is a plain system call, safe between fork and exec
        unsafe {
            cmd.pre_exec(|| {
                let none = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                libc::setrlimit(libc::RLIMIT_CORE, &none);
                Ok(())
            });
        }
        let mut child = cmd
            .stdout(Stdio::null())
            .stderr(std::fs::File::create(&log).expect("create the log"))
            .spawn()
            .expect("spawn warpspec");
        let mut guard = KillOnPanic(Some(child.id() as i32));
        let start = Instant::now();
        while !std::fs::read_dir(&spill)
            .expect("spill dir")
            .flatten()
            .any(|e| {
                e.file_name()
                    .to_string_lossy()
                    .starts_with("warpspec-spill-")
            })
        {
            assert!(
                start.elapsed() < std::time::Duration::from_secs(900),
                "no spill directory appeared: {}",
                std::fs::read_to_string(&log).unwrap_or_default()
            );
            std::thread::sleep(std::time::Duration::from_millis(20));
        }

        // SAFETY: kill has no memory-safety preconditions
        assert_eq!(unsafe { libc::kill(child.id() as i32, sig) }, 0);
        let status = child.wait().expect("wait for warpspec");
        guard.0 = None;
        assert_eq!(status.signal(), Some(sig), "warpspec exits by the signal");
        let left: Vec<_> = std::fs::read_dir(&spill)
            .expect("spill dir")
            .flatten()
            .map(|e| e.file_name())
            .collect();
        assert!(left.is_empty(), "signal {sig} left {left:?}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn killing_warpspec_kills_its_runner() {
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::Stdio;

    // SIGKILL runs no handler in warpspec: the runner's parent-death signal ends it
    let log = target().join("killing_warpspec.log");
    for sig in [libc::SIGTERM, libc::SIGINT, libc::SIGQUIT, libc::SIGKILL] {
        let mut cmd = warpspec(&[
            "check",
            "cli/tests/specs/Slow.tla",
            "--cpu",
            "--threads",
            "2",
        ]);
        // a shell without job control starts background commands with SIGINT ignored,
        // which warpspec keeps, so warpspec starts from the default. SIGQUIT's default
        // also dumps core, which the test has no use for
        // SAFETY: signal and setrlimit are plain system calls, safe between fork and exec
        unsafe {
            cmd.pre_exec(|| {
                libc::signal(libc::SIGINT, libc::SIG_DFL);
                let none = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                libc::setrlimit(libc::RLIMIT_CORE, &none);
                Ok(())
            });
        }
        let mut child = cmd
            .stdout(Stdio::null())
            .stderr(std::fs::File::create(&log).expect("create the log"))
            .spawn()
            .expect("spawn warpspec");
        let mut guard = KillOnPanic(Some(child.id() as i32));
        // the first run compiles the runner
        let runner = child_with_arg(
            &mut child,
            "gen-cpu-bfs",
            std::time::Duration::from_secs(900),
        )
        .unwrap_or_else(|e| panic!("{e}: {}", std::fs::read_to_string(&log).unwrap_or_default()));
        let pid = child.id() as i32;
        if sig == libc::SIGTERM {
            // Ctrl-Z stops the runner with warpspec, and continuing warpspec continues it
            // SAFETY: kill has no memory-safety preconditions
            assert_eq!(unsafe { libc::kill(pid, libc::SIGTSTP) }, 0);
            await_stopped(pid, true);
            await_stopped(runner, true);
            // SAFETY: as above
            assert_eq!(unsafe { libc::kill(pid, libc::SIGCONT) }, 0);
            await_stopped(pid, false);
            await_stopped(runner, false);
        }

        // SAFETY: kill has no memory-safety preconditions
        assert_eq!(unsafe { libc::kill(pid, sig) }, 0);
        let status = child.wait().expect("wait for warpspec");
        guard.0 = None;
        assert_eq!(
            status.signal(),
            Some(sig),
            "warpspec exits by the signal: {status:?}"
        );

        let start = Instant::now();
        while !gone(runner) {
            assert!(
                start.elapsed() < std::time::Duration::from_secs(5),
                "the runner {runner} outlived warpspec after signal {sig}"
            );
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
    }
}

/// SIGTERM while the C compiler builds the model library ends the compiler with warpspec, as
/// it ends cargo and the runner
#[cfg(target_os = "linux")]
#[test]
fn killing_warpspec_kills_its_c_compiler() {
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;

    let dir = fresh_dir("killing-c-compiler");
    std::fs::create_dir_all(&dir).expect("dir");
    // a compiler that never finishes: the probe that discovery runs is its first build
    let cc = dir.join("hang-cc");
    std::fs::write(&cc, "#!/bin/sh\nexec sleep 3600\n").expect("write the compiler");
    std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    // a model of its own, so no earlier test cached its library
    std::fs::write(
        dir.join("HangCc.tla"),
        "---- MODULE HangCc ----\nEXTENDS Naturals\nVARIABLE hang_cc\n\
         Init == hang_cc = 0\nNext == hang_cc < 7 /\\ hang_cc' = hang_cc + 1\n====\n",
    )
    .expect("write spec");
    std::fs::write(dir.join("HangCc.cfg"), "INIT Init\nNEXT Next\n").expect("write cfg");
    let spec = dir.join("HangCc.tla");
    let mut child = warpspec(&[
        "check",
        spec.to_str().expect("utf-8 path"),
        "--cpu",
        "--cpu-backend",
        "c",
        "--json",
    ])
    .env("WARPSPEC_CC", &cc)
    .stdout(Stdio::null())
    .stderr(Stdio::null())
    .spawn()
    .expect("spawn warpspec");
    let mut guard = KillOnPanic(Some(child.id() as i32));
    let compiler = child_with_arg(&mut child, "3600", std::time::Duration::from_secs(120))
        .expect("the compiler starts");
    // SAFETY: kill has no memory-safety preconditions
    assert_eq!(unsafe { libc::kill(child.id() as i32, libc::SIGTERM) }, 0);
    let status = child.wait().expect("wait for warpspec");
    guard.0 = None;
    assert_eq!(status.signal(), Some(libc::SIGTERM), "{status:?}");
    let start = Instant::now();
    while !gone(compiler) {
        assert!(
            start.elapsed() < std::time::Duration::from_secs(5),
            "the compiler {compiler} outlived warpspec"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// `--cpu-backend c` with no C compiler on PATH stops with every candidate it tried and how to
/// get one, downloads nothing into its cache, and never prompts, even on a terminal.
/// `script` gives the run a terminal
#[cfg(target_os = "linux")]
#[test]
fn c_backend_without_a_compiler_stops_with_a_hint() {
    let script = Path::new("/usr/bin/script");
    assert!(
        script.is_file(),
        "the test runs warpspec on a terminal through script(1)"
    );
    let dir = fresh_dir("c-without-a-compiler");
    let empty = dir.join("empty-path");
    std::fs::create_dir_all(&empty).expect("dir");
    // a cache of its own, so no earlier test's model library is found there
    let cache = dir.join("cache");
    let quote = |s: &str| format!("'{}'", s.replace('\'', "'\\''"));
    let at_terminal = |args: &[&str]| -> String {
        let mut line = vec![
            "/usr/bin/env".to_string(),
            "-u".into(),
            "CI".into(),
            "-u".into(),
            "WARPSPEC_CC".into(),
            format!("PATH={}", empty.display()),
            format!("WARPSPEC_GEN={}", generator().display()),
            env!("CARGO_BIN_EXE_warpspec").into(),
        ];
        line.extend(args.iter().map(|a| a.to_string()));
        line.extend(["--cache-dir".into(), cache.display().to_string()]);
        let line: Vec<String> = line.iter().map(|a| quote(a)).collect();
        let out = Command::new(script)
            .args(["-qec", &line.join(" "), "/dev/null"])
            .current_dir(repo())
            .stdin(std::process::Stdio::null())
            .output()
            .expect("run script");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let check = [
        "check",
        "cli/tests/specs/Jugs.tla",
        "--cpu",
        "--cpu-backend",
        "c",
    ];

    let json = at_terminal(&[&check[..], &["--json"]].concat());
    assert!(!json.contains("[y/N]"), "{json}");
    let line = json
        .lines()
        .rev()
        .find(|l| l.trim_start().starts_with('{'))
        .unwrap_or_else(|| panic!("a JSON report: {json}"));
    let v: Value = serde_json::from_str(line.trim()).expect("the report parses");
    assert_eq!(v["result"], "stopped", "{v}");
    let message = v["error"]["message"].as_str().unwrap_or_default();
    for candidate in [
        "clang: not on PATH",
        "gcc: not on PATH",
        "cc: not on PATH",
        "zig: not on PATH",
    ] {
        assert!(message.contains(candidate), "{candidate}: {v}");
    }
    let hint = v["error"]["hint"].as_str().unwrap_or_default();
    for word in ["clang", "gcc", "zig", "WARPSPEC_CC", "--cpu-backend jit"] {
        assert!(hint.contains(word), "{word}: {v}");
    }

    // with progress on the terminal too, it stops rather than asks
    let human = at_terminal(&check);
    assert!(!human.contains("[y/N]"), "{human}");
    assert!(human.contains("no usable C compiler"), "{human}");
    assert!(!cache.join("toolchains").exists());
}

/// A check of a model whose state, at `--int-bits 32`, is wider than the 64 words the model
/// ABI's drivers take, so only the rustc runner runs it
const WIDTH: [&str; 7] = [
    "check",
    "cli/tests/specs/Width.tla",
    "cli/tests/specs/Width.cfg",
    "--cpu",
    "--int-bits",
    "32",
    "--json",
];

/// The fields of a JSON report every CPU backend must agree on: the verdict, its exit code,
/// the counts, and the violation (or `--continue`'s violations), error and trace
fn verdict(v: &Value) -> Value {
    let s = &v["stats"];
    serde_json::json!({
        "result": v["result"],
        "exit_code": v["exit_code"],
        "stats": [s["distinct"], s["generated"], s["depth"]],
        "violation": v["violation"],
        "violations": v["violations"],
        "error": v["error"],
        "trace": v["trace"],
    })
}

/// Each CPU backend checks a model to the same verdict, counts and trace, which are TLC's: a
/// pass, invariant violations and a deadlock with their traces, an encoding overflow with the
/// action that raised it, an invariant's evaluation error, and under `--no-deadlock` the pass
/// or the violation past the deadlock
#[test]
fn cpu_backends_agree_with_each_other_and_tlc() {
    let cases: [(&str, &[&str], &str, i32); 10] = [
        ("ChooseOrderVar", &[], "ok", 0),
        ("TraceRich", &[], "violation", 12),
        ("TraceValues", &[], "violation", 12),
        ("TraceDeadlock", &[], "deadlock", 11),
        ("TraceDeadlock", &["--no-deadlock"], "ok", 0),
        ("DeadBeforeInv", &[], "deadlock", 11),
        ("DeadBeforeInv", &["--no-deadlock"], "violation", 12),
        ("IntOverflow", &[], "error", 75),
        ("TraceOverflow", &[], "error", 75),
        ("MemoChecks", &[], "error", 76),
    ];
    for (name, flags, result, code) in cases {
        let spec = format!("specs/regress/{name}.tla");
        let cfg = format!("specs/regress/{name}.cfg");
        let mut seen: Vec<(&str, Value)> = Vec::new();
        for backend in ["jit", "c", "rustc"] {
            let mut args = vec![
                "check",
                &spec,
                &cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--json",
            ];
            args.extend_from_slice(flags);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(v["cpu_backend"], backend, "{name} {flags:?} {backend}: {v}");
            assert_eq!(v["result"], result, "{name} {flags:?} {backend}: {v}");
            assert_eq!(
                out.status.code(),
                Some(code),
                "{name} {flags:?} {backend}: {v}"
            );
            if name == "TraceOverflow" {
                assert_eq!(v["error"]["action"], "Div", "{backend}: {v}");
            }
            seen.push((backend, verdict(&v)));
        }
        let (_, rustc) = seen.last().expect("three backends");
        for (backend, v) in &seen {
            assert_eq!(v, rustc, "{name} {flags:?}: {backend} and rustc disagree");
        }
    }
    // TLC's counts for the pass, from specs/regress/manifest.json
    let v = json(&run(&[
        "check",
        "specs/regress/ChooseOrderVar.tla",
        "--cpu",
        "--cpu-backend",
        "c",
        "--json",
    ]));
    assert_eq!(counts(&v), (216, 494, 6), "{v}");
    let v = json(&run(&[
        "check",
        "specs/regress/TraceRich.tla",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]));
    assert!(
        v["trace"].as_array().is_some_and(|t| t.len() > 1),
        "a trace with its states: {v}"
    );
}

/// Integer arithmetic the generator got wrong and initial states it could not encode, found by
/// differential fuzzing against TLC: `\div` floors for a negative divisor, `(-1) + (IF ...)`
/// keeps its negation on the constant, and an initial state past an invariant's bound is that
/// invariant's violation. Each verdict, failing invariant and pass's counts are TLC's, from
/// specs/regress/manifest.json
#[test]
fn negative_arithmetic_and_initial_states_past_bounds_match_tlc() {
    struct Case {
        module: &'static str,
        cfg: &'static str,
        result: &'static str,
        code: i32,
        /// The failing invariant, which the initial state violates
        property: Option<&'static str>,
        /// A pass's distinct, generated and depth
        counts: Option<(u64, u64, u64)>,
    }
    let case = |module, cfg, result, code, property, counts| Case {
        module,
        cfg,
        result,
        code,
        property,
        counts,
    };
    let cases = [
        case("FloorDiv", "FloorDiv", "ok", 0, None, Some((90, 180, 1))),
        // TLC's % stops on a divisor that is not positive
        case("FloorDiv", "FloorDivModErr", "error", 76, None, None),
        case(
            "NegLiteral",
            "NegLiteral",
            "violation",
            12,
            Some("Inv"),
            None,
        ),
        case(
            "NegLiteral",
            "NegLiteralExact",
            "ok",
            0,
            None,
            Some((3, 6, 1)),
        ),
        case(
            "InitPastBound",
            "InitPastBound",
            "violation",
            12,
            Some("IntInv"),
            None,
        ),
        case(
            "InitPastBound",
            "InitPastBoundSeq",
            "violation",
            12,
            Some("SeqInv"),
            None,
        ),
    ];
    // each check spends most of its time starting up, so they run side by side
    std::thread::scope(|scope| {
        for c in &cases {
            for backend in ["jit", "c"] {
                scope.spawn(move || {
                    let spec = format!("specs/regress/{}.tla", c.module);
                    let cfg = format!("specs/regress/{}.cfg", c.cfg);
                    let out = run(&[
                        "check",
                        &spec,
                        &cfg,
                        "--cpu",
                        "--cpu-backend",
                        backend,
                        "--json",
                    ]);
                    let v = json(&out);
                    let at = format!("{} {backend}: {v}", c.cfg);
                    assert_eq!(v["result"], c.result, "{at}");
                    assert_eq!(out.status.code(), Some(c.code), "{at}");
                    if c.result == "error" {
                        assert_eq!(v["error"]["kind"], "evaluation", "{at}");
                    }
                    if let Some(p) = c.property {
                        assert_eq!(v["violation"]["property"], p, "{at}");
                        assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{at}");
                    }
                    if let Some(want) = c.counts {
                        assert_eq!(counts(&v), want, "{at}");
                    }
                });
            }
        }
    });
}

/// Several successors of one state failing at once (two actions, one of them once per value
/// of a set, beside kept successors) reach the same report under jit, c and rustc: the
/// model ABI's backends send one overflow event and count the rest, so the generated totals
/// under `--continue` and the precedence of a same-level violation over the errors match
#[test]
fn several_overflows_from_one_state_agree_across_cpu_backends() {
    struct Case {
        cfg: &'static str,
        flags: &'static [&'static str],
        result: &'static str,
        code: i32,
        // the action the error names, where the case checks one
        action: Option<&'static str>,
    }
    let case = |cfg, flags, result, code, action| Case {
        cfg,
        flags,
        result,
        code,
        action,
    };
    let cases = [
        case("MultiOverflow", &[], "error", 75, Some("DivA")),
        case(
            "MultiOverflow",
            &["--no-deadlock"],
            "error",
            75,
            Some("DivA"),
        ),
        case("MultiOverflow", &["--continue"], "error", 75, None),
        case("MultiOverflowInv", &[], "violation", 12, None),
        case(
            "MultiOverflowInv",
            &["--no-deadlock"],
            "violation",
            12,
            None,
        ),
        case("MultiOverflowInv", &["--continue"], "violation", 12, None),
    ];
    for Case {
        cfg,
        flags,
        result,
        code,
        action,
    } in cases
    {
        let cfg = format!("cli/tests/specs/{cfg}.cfg");
        let mut seen: Vec<(&str, Value)> = Vec::new();
        for backend in ["jit", "c", "rustc"] {
            let mut args = vec![
                "check",
                "cli/tests/specs/MultiOverflow.tla",
                &cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(flags);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{cfg} {flags:?} {backend}");
            assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            assert_eq!(v["result"], result, "{at}: {v}");
            assert_eq!(out.status.code(), Some(code), "{at}: {v}");
            if let Some(a) = action {
                assert_eq!(v["error"]["action"], a, "{at}: {v}");
            }
            if flags == ["--continue"] {
                assert_eq!(counts(&v), (12, 60, 4), "{at}: {v}");
            }
            seen.push((backend, verdict(&v)));
        }
        let (_, rustc) = seen.last().expect("three backends");
        for (backend, v) in &seen {
            assert_eq!(v, rustc, "{cfg} {flags:?}: {backend} and rustc disagree");
        }
    }
}

/// A JSON report without what may differ between two runs of the same check: timings, rates,
/// memory and the table sized from it, the cache, the CPU backend, and the name the runner
/// gives the model
fn comparable(mut v: Value) -> Value {
    fn strip(v: &mut Value) {
        match v {
            Value::Object(m) => {
                m.retain(|k, _| {
                    !(k == "seconds"
                        || k.ends_with("_s")
                        || k.ends_with("per_s")
                        || k == "peak_rss"
                        || k == "timings"
                        || k == "cache"
                        || k == "cpu_backend")
                });
                m.values_mut().for_each(strip);
            }
            Value::Array(xs) => xs.iter_mut().for_each(strip),
            _ => {}
        }
    }
    strip(&mut v);
    if let Some(r) = v.get_mut("runner").and_then(Value::as_object_mut) {
        r.remove("spec");
        // the fingerprint table is sized from the memory free when the run starts
        if let Some(x) = r.get_mut("extra").and_then(Value::as_object_mut) {
            x.remove("slots");
            x.remove("auto");
        }
    }
    v
}

/// The liveness pass runs on every CPU backend, with no rustc for jit and c: each reaches the
/// same report as the rustc runner, field for field (lasso counterexamples and fairness
/// included), and TLC's verdict, on the regress liveness models (WF, SF, `~>`, `[]<>`, `<>[]`,
/// initial and `[][A]_v` conjuncts, ENABLED), a two-process lock under strong and weak
/// fairness, atoms that raise evaluation errors or leave TLC's integers in state, ENABLED and
/// step atoms, `[][A]_v` under a SYMMETRY, and the same models under `--skip-liveness`
#[test]
fn cpu_backends_agree_on_liveness() {
    let r = "specs/regress";
    let t = "cli/tests/specs";
    let cases: Vec<(String, String, &[&str], &str, i32)> = [
        (r, "LiveCounter", "LiveCounter", &[][..], "ok", 0),
        (
            r,
            "LiveCounter",
            "LiveCounter",
            &["--skip-liveness"],
            "ok",
            0,
        ),
        (r, "LiveCounter", "LiveCounterUnfair", &[], "violation", 13),
        (
            r,
            "LiveCounter",
            "LiveCounterUnfair",
            &["--skip-liveness"],
            "ok",
            0,
        ),
        (
            r,
            "LiveCounter",
            "LiveCounterUnfairInf",
            &[],
            "violation",
            13,
        ),
        (
            r,
            "LiveCounter",
            "LiveCounterUnfairLeads",
            &[],
            "violation",
            13,
        ),
        (
            r,
            "LiveCounter",
            "LiveCounterStaysLow",
            &[],
            "violation",
            13,
        ),
        (
            r,
            "LiveCounter",
            "LiveCounterStaysLow",
            &["--no-trace"],
            "violation",
            13,
        ),
        (r, "LiveCounter", "LiveCounterAction", &[], "violation", 13),
        (r, "LiveCounter", "LiveCounterInit", &[], "violation", 13),
        (r, "LiveTerm", "LiveTerm", &[], "ok", 0),
        (r, "LiveTerm", "LiveTermEachDone", &[], "violation", 13),
        (r, "LiveLoop", "LiveLoop", &[], "violation", 13),
        (r, "LiveStrong", "LiveStrong", &[], "ok", 0),
        (r, "LiveStrong", "LiveWeak", &[], "violation", 13),
        (r, "LiveIdle", "LiveIdle", &[], "violation", 13),
        (r, "LiveReview", "LiveReviewFairOrder", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewInitOnly", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewImpliedStutter", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewImpliedError", &[], "error", 76),
        (
            r,
            "LiveReview",
            "LiveReviewAngleStutter",
            &[],
            "violation",
            13,
        ),
        (r, "LiveReview", "LiveReviewNamed", &[], "violation", 13),
        (r, "LiveReview", "LiveReviewAngle", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewEnabled", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewIf", &[], "ok", 0),
        (r, "LiveReview", "LiveReviewInitMany", &[], "violation", 13),
        (r, "LiveReview", "LiveReviewMixed", &[], "violation", 13),
        (
            r,
            "LiveReview",
            "LiveReviewActionFirst",
            &[],
            "violation",
            13,
        ),
        (r, "ParamStateLive", "ParamStateLive", &[], "ok", 0),
        (
            r,
            "ParamStateLive",
            "ParamStateLiveBack",
            &[],
            "violation",
            13,
        ),
        (r, "FairScope", "FairScope", &[], "ok", 0),
        (r, "FairScope", "FairScopeArgs", &[], "ok", 0),
        (r, "FairScope", "FairScopeOwn", &[], "violation", 13),
        (r, "SearchOrder", "SearchOrderLiveFails", &[], "error", 76),
        (t, "MiniLock", "MiniLock", &[], "ok", 0),
        (t, "MiniLock", "MiniLockWeak", &[], "violation", 13),
        (t, "MiniLock", "MiniLockWeak", &["--skip-liveness"], "ok", 0),
        (t, "LiveAtomErrors", "LiveAtomStateErr", &[], "error", 76),
        (
            t,
            "LiveAtomErrors",
            "LiveAtomStateOverflow",
            &[],
            "error",
            76,
        ),
        (t, "LiveAtomErrors", "LiveAtomFairErr", &[], "error", 76),
        (t, "LiveAtomErrors", "LiveAtomStepErr", &[], "error", 76),
        (
            t,
            "LiveAtomErrors",
            "LiveAtomStepOverflow",
            &[],
            "error",
            76,
        ),
        (t, "LiveAtomErrors", "LiveAtomActionErr", &[], "error", 76),
        (
            t,
            "LiveAtomErrors",
            "LiveAtomActionErr",
            &["--skip-liveness"],
            "deadlock",
            11,
        ),
        (t, "SymOwner", "SymOwner", &[], "ok", 0),
        (t, "SymOwner", "SymOwnerStays", &[], "violation", 13),
        (t, "SymOwner", "SymOwnerOne", &[], "ok", 0),
    ]
    .into_iter()
    .map(|(dir, tla, cfg, flags, result, code)| {
        (
            format!("{dir}/{tla}.tla"),
            format!("{dir}/{cfg}.cfg"),
            flags,
            result,
            code,
        )
    })
    .collect();
    let mut lassos = 0;
    for (spec, cfg, flags, result, code) in &cases {
        let mut seen: Vec<(&str, Value)> = Vec::new();
        for backend in ["jit", "c", "rustc"] {
            let mut args = vec![
                "check",
                spec,
                cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--json",
            ];
            args.extend_from_slice(flags);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{cfg} {flags:?} {backend}");
            assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            assert_eq!(v["result"], *result, "{at}: {v}");
            assert_eq!(out.status.code(), Some(*code), "{at}: {v}");
            // no note says the check fell back or ran without its PROPERTIES
            assert!(
                !v["notes"].to_string().contains("rustc runner"),
                "{at}: {v}"
            );
            seen.push((backend, comparable(v)));
        }
        let (_, rustc) = seen.last().expect("three backends");
        for (backend, v) in &seen {
            assert_eq!(v, rustc, "{cfg} {flags:?}: {backend} and rustc disagree");
        }
        if !rustc["lasso_trace"].is_null() {
            lassos += 1;
        }
        if flags.contains(&"--skip-liveness") {
            assert!(
                rustc["notes"].to_string().contains("SAFETY ONLY"),
                "{cfg}: {rustc}"
            );
        }
    }
    // the temporal failures carry their lassos
    assert!(lassos >= 12, "{lassos} lasso traces");
}

/// PATH without the directories that hold cargo or rustc, as on a machine that installed
/// only warpspec's binaries and a C toolchain
fn path_without_cargo() -> std::ffi::OsString {
    let exe = |dir: &Path, tool: &str| {
        dir.join(format!("{tool}{}", std::env::consts::EXE_SUFFIX))
            .is_file()
    };
    let kept: Vec<PathBuf> = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|d| !exe(d, "cargo") && !exe(d, "rustc"))
        .collect();
    assert!(
        kept.iter()
            .any(|d| exe(d, "cc") || exe(d, "gcc") || exe(d, "clang")),
        "the C backend's part of this test needs a C compiler outside cargo's directories"
    );
    std::env::join_paths(kept).expect("a PATH")
}

/// With no cargo on PATH a check runs on the JIT or a C compiler's library, and a model
/// only rustc can run stops with what to install, rather than a cargo error
#[test]
fn checks_run_without_cargo_on_path() {
    let path = path_without_cargo();
    // a cache of its own, so no runner an earlier check built with cargo stands in
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(args)
            .arg("--cache-dir")
            .arg(cache.path())
            .env("WARPSPEC_GEN", generator())
            .env("PATH", &path)
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .current_dir(repo())
            .output()
            .expect("run warpspec")
    };
    for backend in ["auto", "jit", "c"] {
        let out = check(&[
            "check",
            "specs/regress/ChooseOrderVar.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (216, 494, 6), "{backend}: {v}");
        let want = if backend == "c" { "c" } else { "jit" };
        assert_eq!(v["cpu_backend"], want, "{backend}: {v}");
    }

    // the liveness pass runs on the JIT too, so a liveness check needs no cargo
    let out = check(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounterStaysLow.cfg",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(13), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["violation"]["property"], "StaysLow", "{v}");
    assert!(v["lasso_trace"]["cycle"].is_array(), "{v}");

    // a model only the rustc runner runs needs cargo
    let out = check(&WIDTH);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "build", "{v}");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(msg.contains("cargo is not on PATH"), "{v}");
    assert!(
        msg.contains("past the 64"),
        "says why rustc was needed: {v}"
    );
    assert!(
        v["error"]["hint"]
            .as_str()
            .is_some_and(|h| h.contains("rustup")),
        "{v}"
    );
    // --skip-liveness leaves a model the JIT runs
    let out = check(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        "--cpu",
        "--skip-liveness",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
}

/// A GPU simulation's trace replays its failing behavior on the CPU runner
/// (`gen-cpu-simulate --replay`), which the zero-rustc runner runs with no cargo on PATH:
/// the behavior it walks alone is the one the whole run reported, with the same trace
#[test]
fn simulation_replays_without_cargo_on_path() {
    let path = path_without_cargo();
    let cache = tempfile::tempdir().expect("temp dir");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "cli/tests/specs/Jugs.tla",
            "--simulate",
            "--seed",
            "3",
            "--cpu",
            "--json",
        ])
        .arg("--cache-dir")
        .arg(cache.path())
        .env("WARPSPEC_GEN", generator())
        .env("PATH", &path)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    let run = json(&out);
    assert_eq!(out.status.code(), Some(12), "{run}");
    assert_eq!(run["cpu_backend"], "jit", "{run}");
    let failing = run["simulation"]["failing_trace"]
        .as_u64()
        .expect("a failing behavior");

    // the model and its C lowering, as a check that handed its model to the CPU lowers it
    let dir = tempfile::tempdir().expect("temp dir");
    let model = dir.path().join("model.rs");
    let lowered = Command::new(generator())
        .arg(repo().join("cli/tests/specs/Jugs.tla"))
        .arg(repo().join("cli/tests/specs/Jugs.cfg"))
        .arg(&model)
        .arg("--emit-c")
        .arg(dir.path().join("model.c"))
        .output()
        .expect("run the generator");
    assert!(
        lowered.status.success(),
        "{}",
        String::from_utf8_lossy(&lowered.stderr)
    );
    let replay = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("__runner")
        .arg("--model")
        .arg(&model)
        .arg("--description")
        .arg(dir.path().join("model.json"))
        .args(["--", "gen-cpu-simulate", "--installed", "--threads", "1"])
        .args(["--num-traces", "10000", "--depth", "100", "--seed", "3"])
        .args(["--replay", &failing.to_string()])
        .env("PATH", &path)
        .output()
        .expect("run the zero-rustc runner");
    let v: Value = serde_json::from_str(stdout(&replay).trim())
        .unwrap_or_else(|e| panic!("{e}: {}", stdout(&replay)));
    assert!(!replay.status.success(), "{v}");
    assert_eq!(v["simulation"]["failing_trace"], failing, "{v}");
    assert_eq!(v["trace"], run["trace"], "{v}");
}

/// `auto` checks a model the zero-rustc backends cannot lower with rustc and says why; an
/// explicit `jit` or `c` refuses it with what to change; a bad variable is a usage error
#[test]
fn cpu_backend_choice_falls_back_or_refuses() {
    // a liveness check is the JIT's under auto, with no note
    let v = json(&run(&[
        "check",
        "specs/regress/LiveCounter.tla",
        "specs/regress/LiveCounter.cfg",
        "--cpu",
        "--json",
    ]));
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert!(!v["notes"].to_string().contains("zero-rustc"), "{v}");

    let wide = WIDTH;
    let v = json(&run(&wide));
    assert_eq!(v["cpu_backend"], "rustc", "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    let notes = v["notes"].to_string();
    assert!(
        notes.contains("zero-rustc") && notes.contains("rustc runner"),
        "{v}"
    );
    let v = json(&run(&[&wide[..], &["--cpu-backend", "rustc"]].concat()));
    assert_eq!(v["cpu_backend"], "rustc", "{v}");
    assert!(!v["notes"].to_string().contains("zero-rustc"), "{v}");

    for backend in ["jit", "c"] {
        let out = run(&[&wide[..], &["--cpu-backend", backend]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "usage", "{v}");
        let msg = v["error"]["message"].as_str().expect("a message");
        assert!(msg.contains(&format!("--cpu-backend {backend}")), "{v}");
        let hint = v["error"]["hint"].as_str().expect("a hint");
        assert!(hint.contains("--int-bits"), "{v}");
    }

    let out = warpspec(&wide)
        .env("WARPSPEC_CPU_BACKEND", "llvm")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("WARPSPEC_CPU_BACKEND=llvm")),
        "{v}"
    );
    // the variable picks the backend when the flag does not
    let out = warpspec(&[
        "check",
        "specs/regress/ChooseOrderVar.tla",
        "--cpu",
        "--json",
    ])
    .env("WARPSPEC_CPU_BACKEND", "c")
    .output()
    .expect("run warpspec");
    assert_eq!(json(&out)["cpu_backend"], "c");
}

/// The JIT's verification and the C library are cached with the model, so a second check
/// compiles nothing; the human report names the backend
#[test]
fn zero_rustc_backends_cache_their_model() {
    let dir = tempfile::tempdir().expect("temp dir");
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos()
        % 1_000_000_000
        + 10;
    std::fs::write(
        dir.path().join("Up.tla"),
        "---- MODULE Up ----\nEXTENDS Naturals\nCONSTANT N\nVARIABLE x\n\
         Init == x = N\nNext == x < N + 5 /\\ x' = x + 1\nInv == x <= N + 5\n====\n",
    )
    .expect("write spec");
    std::fs::write(
        dir.path().join("Up.cfg"),
        format!(
            "CONSTANT N = {nonce}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"
        ),
    )
    .expect("write cfg");
    let spec = dir.path().join("Up.tla");
    let spec = spec.to_str().expect("utf-8 path");
    for backend in ["jit", "c"] {
        let args = ["check", spec, "--cpu", "--cpu-backend", backend, "--json"];
        let cold = json(&run(&args));
        let warm = json(&run(&args));
        for v in [&cold, &warm] {
            assert_eq!(v["result"], "ok", "{v}");
            assert_eq!(counts(v), (6, 6, 6), "{v}");
            assert_eq!(v["cpu_backend"], backend, "{v}");
        }
        assert_eq!(cold["cache"]["hit"], false, "{backend}: {cold}");
        assert_eq!(warm["cache"]["hit"], true, "{backend}: {warm}");
        assert_eq!(warm["timings"]["build_s"], 0.0, "{backend}: {warm}");
    }
    let human = run(&[
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "c",
        "--threads",
        "2",
    ]);
    assert!(
        stdout(&human).contains("on the CPU (2 threads) with the C model library"),
        "{}",
        stdout(&human)
    );
}

/// A cached C lowering is used only as the pair the generator hashed: a description whose
/// checks were dropped, or a safety-only `model.c` beside a description with liveness checks,
/// is lowered again rather than passing a property nothing checked, and the JIT refuses a
/// description whose liveness tables are not its model's however it is handed one
#[test]
fn a_cached_lowering_cannot_drop_a_liveness_check() {
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |backend: &str, flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "specs/regress/LiveCounter.tla",
                "specs/regress/LiveCounterStaysLow.cfg",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ])
            .args(flags)
            .arg("--cache-dir")
            .arg(cache.path())
            .env("WARPSPEC_GEN", generator())
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .current_dir(repo())
            .output()
            .expect("run warpspec")
    };
    // models/<key>/zero/<lowering>/, each with its model.c and model.json
    let lowerings = || -> Vec<PathBuf> {
        std::fs::read_dir(cache.path().join("models"))
            .expect("the cache's models")
            .filter_map(|m| std::fs::read_dir(m.ok()?.path().join("zero")).ok())
            .flatten()
            .filter_map(|l| Some(l.ok()?.path()))
            .filter(|d| d.join("model.json").is_file())
            .collect()
    };
    let checks = |dir: &Path| -> usize {
        let d: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.join("model.json")).expect("read the description"),
        )
        .expect("a description");
        d["liveness"]["lowered"]["checks"]
            .as_array()
            .map_or(0, Vec::len)
    };
    let violated = |out: &Output, what: &str| {
        let v = json(out);
        assert_eq!(out.status.code(), Some(13), "{what}: {v}");
        assert_eq!(v["result"], "violation", "{what}: {v}");
        assert!(!v["lasso_trace"].is_null(), "{what}: {v}");
    };

    violated(&check("jit", &[]), "cold");
    let live = match &lowerings()[..] {
        [one] => one.clone(),
        all => panic!("one lowering: {all:?}"),
    };
    assert_eq!(checks(&live), 1, "StaysLow's check");

    // the description's checks dropped
    let desc = live.join("model.json");
    let mut d: Value =
        serde_json::from_str(&std::fs::read_to_string(&desc).expect("read")).expect("json");
    d["liveness"]["lowered"]["checks"] = Value::Array(Vec::new());
    std::fs::write(&desc, d.to_string()).expect("edit the description");
    for backend in ["jit", "c"] {
        violated(&check(backend, &[]), &format!("{backend}, checks dropped"));
        assert_eq!(checks(&live), 1, "{backend}: lowered again");
    }

    // the C of the same spec's safety-only model beside the description with its check
    let out = check("c", &["--skip-liveness"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let safety = lowerings()
        .into_iter()
        .find(|l| checks(l) == 0)
        .expect("the safety-only lowering");
    std::fs::copy(safety.join("model.c"), live.join("model.c")).expect("swap the C");
    for backend in ["c", "jit"] {
        violated(&check(backend, &[]), &format!("{backend}, safety-only C"));
    }

    // past the cache, the JIT itself refuses a description whose tables are not the model's
    let edited = tempfile::tempdir().expect("temp dir");
    let desc = edited.path().join("model.json");
    let mut d: Value = serde_json::from_str(
        &std::fs::read_to_string(live.join("model.json")).expect("read the description"),
    )
    .expect("a description");
    d["liveness"]["lowered"]["checks"] = Value::Array(Vec::new());
    std::fs::write(&desc, d.to_string()).expect("write the description");
    let model = live
        .parent()
        .and_then(Path::parent)
        .expect("the model's directory")
        .join("model.rs");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("__runner")
        .arg("--model")
        .arg(&model)
        .arg("--description")
        .arg(&desc)
        .args(["--", "gen-cpu-bfs", "--installed", "--threads", "1"])
        .output()
        .expect("run the runner");
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains("the model's liveness atoms and its description's liveness tables disagree"),
        "{err}"
    );
}

/// A model wider than the 64 words the model ABI's drivers take goes to the rustc runner
/// under `auto`, and an explicit zero-rustc backend refuses it before compiling anything
#[test]
fn a_model_past_the_abi_width_goes_to_rustc() {
    let args = WIDTH;
    let v = json(&run(&args));
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(counts(&v), (3, 3, 3), "TLC's counts: {v}");
    assert_eq!(v["cpu_backend"], "rustc", "{v}");
    assert!(v["notes"].to_string().contains("model ABI"), "{v}");
    for backend in ["jit", "c"] {
        let out = run(&[&args[..], &["--cpu-backend", backend]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("past the 64")),
            "{backend}: {v}"
        );
    }
}

/// A generator that lowers the same Rust model to other C gets a lowering of its own in the
/// cache, so a later check by the first generator runs the first generator's library
#[cfg(unix)]
#[test]
fn each_generators_c_lowering_is_cached_apart() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().expect("temp dir");
    // the real generator, with an #error appended to the C it writes
    let other = dir.path().join("gen-b");
    std::fs::write(
        &other,
        format!(
            "#!/bin/sh\n\"{}\" \"$@\" || exit $?\nwhile [ $# -gt 0 ]; do\n  \
             if [ \"$1\" = --emit-c ]; then echo '#error generator b' >> \"$2\"; fi\n  \
             shift\ndone\n",
            generator().display()
        ),
    )
    .expect("write generator b");
    std::fs::set_permissions(&other, std::fs::Permissions::from_mode(0o755))
        .expect("make generator b executable");
    let cache = dir.path().join("cache");
    let check = |generator: &Path| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "specs/regress/ChooseOrderVar.tla",
                "--cpu",
                "--cpu-backend",
                "c",
                "--json",
            ])
            .arg("--cache-dir")
            .arg(&cache)
            .env("WARPSPEC_GEN", generator)
            .env_remove("WARPSPEC_CACHE_DIR")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let (code, v) = check(generator());
    assert_eq!((code, counts(&v)), (Some(0), (216, 494, 6)), "{v}");
    let (code, v) = check(&other);
    assert_eq!(code, Some(1), "generator b's C does not compile: {v}");
    assert_eq!(v["error"]["kind"], "build", "{v}");
    // the first generator's record and lowering are untouched by the second's
    let (code, v) = check(generator());
    assert_eq!((code, counts(&v)), (Some(0), (216, 494, 6)), "{v}");
    assert_eq!(v["cache"]["inputs_hit"], true, "{v}");
    let model_dir = Path::new(v["cache"]["dir"].as_str().expect("a model dir"));
    let lowerings = std::fs::read_dir(model_dir.join("zero"))
        .expect("the lowerings")
        .count();
    assert_eq!(lowerings, 2, "one lowering per generator");
}

/// The JIT loads the IR the generator wrote beside its C lowering instead of lowering the Rust
/// model again, and lowers the model itself, to the same counts, when the file is of another
/// build's IR, was lowered from other generated Rust, or is not IR at all
#[test]
fn the_jit_runs_the_generators_ir_or_lowers_the_model_itself() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cache = dir.path().join("cache");
    let check = || {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "specs/regress/ChooseOrderVar.tla",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .arg("--cache-dir")
            .arg(&cache)
            .env("WARPSPEC_GEN", generator())
            .env_remove("WARPSPEC_CACHE_DIR")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    let (code, v) = check();
    assert_eq!((code, counts(&v)), (Some(0), (216, 494, 6)), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    let model_dir = Path::new(v["cache"]["dir"].as_str().expect("a model dir")).to_path_buf();
    let lowering = std::fs::read_dir(model_dir.join("zero"))
        .expect("the lowering")
        .next()
        .expect("one lowering")
        .expect("a directory entry")
        .path();
    let lir = lowering.join("model.lir");
    let ir: Value =
        serde_json::from_str(&std::fs::read_to_string(&lir).expect("the generator's IR"))
            .expect("the IR is JSON");
    assert!(
        ir["funcs"].as_array().is_some_and(|f| !f.is_empty()),
        "{ir}"
    );

    // the cache hashes the IR with the lowering, so an edited file is regenerated, never run
    std::fs::write(&lir, "not the IR").expect("write the IR");
    let (code, v) = check();
    assert_eq!((code, counts(&v)), (Some(0), (216, 494, 6)), "{v}");
    assert_eq!(v["cache"]["inputs_hit"], false, "{v}");
    std::fs::write(&lir, ir.to_string()).expect("restore the IR");

    // the runner, given the files directly, compiles what the IR file holds, so IR with no
    // functions fails; another build's IR, IR lowered from other generated Rust (the broken
    // IR, which would fail if the JIT ran it), and a file that is not IR leave the JIT to
    // lower the model
    let model = model_dir.join("model.rs");
    let files = tempfile::tempdir().expect("temp dir");
    std::fs::copy(lowering.join("model.json"), files.path().join("model.json"))
        .expect("copy the description");
    let runner = |text: &str| {
        std::fs::write(files.path().join("model.lir"), text).expect("write the IR");
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("__runner")
            .arg("--model")
            .arg(&model)
            .arg("--description")
            .arg(files.path().join("model.json"))
            .args(["--", "gen-cpu-bfs", "--installed", "--threads", "1"])
            .output()
            .expect("run the runner");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned()
                + &String::from_utf8_lossy(&out.stderr),
        )
    };
    let (code, out) = runner(&ir.to_string());
    assert_eq!(code, Some(0), "{out}");
    assert!(out.contains("\"distinct\":216"), "{out}");
    let mut empty = ir.clone();
    empty["funcs"] = Value::Array(Vec::new());
    let (code, out) = runner(&empty.to_string());
    assert_eq!(code, Some(1), "{out}");
    assert!(out.contains("successors"), "{out}");
    let mut other = ir.clone();
    other["format"] = Value::String("0000000000000000".into());
    let mut foreign = empty.clone();
    foreign["source"] = Value::String("0".repeat(64));
    for text in [
        other.to_string(),
        foreign.to_string(),
        "not the IR".to_string(),
    ] {
        let (code, out) = runner(&text);
        assert_eq!(code, Some(0), "{out}");
        assert!(out.contains("\"distinct\":216"), "{out}");
    }
}

/// A generator from before `--emit-c` stops a zero-rustc check with what to do, not with
/// the generator's own usage error
#[cfg(unix)]
#[test]
fn a_generator_without_emit_c_is_named() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().expect("temp dir");
    let old = dir.path().join("gen-old");
    std::fs::write(
        &old,
        "#!/bin/sh\necho \"error: unexpected argument '--emit-c' found\" >&2\nexit 2\n",
    )
    .expect("write the old generator");
    std::fs::set_permissions(&old, std::fs::Permissions::from_mode(0o755))
        .expect("make it executable");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "specs/regress/ChooseOrderVar.tla",
            "--cpu",
            "--json",
        ])
        .arg("--cache-dir")
        .arg(dir.path().join("cache"))
        .env("WARPSPEC_GEN", &old)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("predates --emit-c")),
        "{v}"
    );
    assert!(
        v["error"]["hint"]
            .as_str()
            .is_some_and(|h| h.contains("--cpu-backend rustc")),
        "{v}"
    );
}

/// Copies the checkpoint directory `from` to a fresh `to`, so each recovery resumes the same
/// save
fn copy_checkpoint(from: &Path, to: &Path) {
    let _ = std::fs::remove_dir_all(to);
    std::fs::create_dir_all(to).expect("checkpoint copy");
    for e in std::fs::read_dir(from).expect("checkpoint dir").flatten() {
        let dst = to.join(e.file_name());
        if e.file_type().expect("file type").is_dir() {
            copy_checkpoint(&e.path(), &dst);
        } else {
            std::fs::copy(e.path(), dst).expect("copy checkpoint file");
        }
    }
}

/// A checkpoint names the generated model, not how it was compiled: one saved under jit, c or
/// rustc resumes under each of them and under auto to the uninterrupted run's counts. The
/// model is 17 words, which the model ABI's drivers pad to 20 and rustc's runner does not,
/// and the rustc runner's manifest orders its keys as the zero-rustc runner's does not
#[test]
fn checkpoints_resume_under_every_cpu_backend() {
    let dir = fresh_dir("checkpoint-backends");
    std::fs::create_dir_all(&dir).expect("dir");
    std::fs::write(
        dir.join("Wide17.tla"),
        "---- MODULE Wide17 ----\nEXTENDS Naturals\nVARIABLE x\n\
         Init == x = [i \\in 1..34 |-> 0]\n\
         Next == \\E i \\in 1..3 : x[i] < 2 /\\ x' = [x EXCEPT ![i] = @ + 1]\n====\n",
    )
    .expect("write spec");
    std::fs::write(
        dir.join("Wide17.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write cfg");
    let spec = dir.join("Wide17.tla");
    let spec = spec.to_str().expect("utf-8 path");
    let check = |backend: &str, flag: &str, ckpt: &Path| -> Command {
        warpspec(&[
            "check",
            spec,
            "--cpu",
            "--int-bits",
            "32",
            "--cpu-backend",
            backend,
            flag,
            ckpt.to_str().expect("utf-8 path"),
            "--json",
        ])
    };
    for saved in ["jit", "c", "rustc"] {
        let ckpt = dir.join(format!("saved-{saved}"));
        let out = check(saved, "--checkpoint", &ckpt)
            .env("TLAGPU_PAUSE_AT_DEPTH", "3")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(v["result"], "paused", "{saved}: {v}");
        assert_eq!(v["cpu_backend"], saved, "{v}");
        let manifest: Value =
            serde_json::from_slice(&std::fs::read(ckpt.join("manifest.json")).expect("manifest"))
                .expect("manifest json");
        assert_eq!(
            manifest["identity"]["state_words"], 17,
            "{saved}: {manifest}"
        );
        for (resume, runs) in [
            ("auto", "jit"),
            ("jit", "jit"),
            ("c", "c"),
            ("rustc", "rustc"),
        ] {
            let copy = dir.join(format!("{saved}-to-{resume}"));
            copy_checkpoint(&ckpt, &copy);
            let out = check(resume, "--recover", &copy)
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{saved} -> {resume}: {v}");
            assert_eq!(v["cpu_backend"], runs, "{saved} -> {resume}: {v}");
            assert_eq!(counts(&v), (27, 55, 7), "{saved} -> {resume}: {v}");
            assert_eq!(
                v["checkpoint"]["recovered_depth"], 3,
                "{saved} -> {resume}: {v}"
            );
        }
    }
}

/// `--dump-dot` and `--coverage` under every CPU backend: the zero-rustc backends run the
/// labeled search through the model ABI, so each writes the dump and counts rustc does and
/// reaches the plain search's verdict, with deadlock checked and under `--no-deadlock`, and
/// each places a successor that fails to evaluate where `successors` met it and labels each
/// copy of a successor with the action that built it
#[test]
fn dump_dot_and_coverage_agree_across_cpu_backends() {
    let cases: [(&str, &[&str], &str, i32); 8] = [
        ("cli/tests/specs/Coverage.tla", &[], "ok", 0),
        // each backend's labeled successors give each copy the action that built it
        ("cli/tests/specs/MultiLabel.tla", &[], "ok", 0),
        // a state whose successors the CONSTRAINT all pruned is ranked
        ("cli/tests/specs/OnlyPruned.tla", &[], "ok", 0),
        // the dump keeps Big's step, built before Div fails to evaluate
        ("cli/tests/specs/DivStep.tla", &[], "violation", 12),
        ("specs/regress/TraceDeadlock.tla", &[], "deadlock", 11),
        (
            "specs/regress/TraceDeadlock.tla",
            &["--no-deadlock"],
            "ok",
            0,
        ),
        // the deadlock outranks the deeper invariant found expanding the same level
        ("specs/regress/DeadBeforeInv.tla", &[], "deadlock", 11),
        (
            "specs/regress/DeadBeforeInv.tla",
            &["--no-deadlock"],
            "violation",
            12,
        ),
    ];
    let dir = tempfile::tempdir().expect("temp dir");
    for (spec, flags, result, code) in cases {
        let mut args = vec!["check", spec, "--cpu", "--cpu-backend", "rustc", "--json"];
        args.extend_from_slice(flags);
        let plain = json(&run(&args));
        assert_eq!(plain["result"], result, "{spec} {flags:?}: {plain}");

        let mut seen = Vec::new();
        for backend in ["jit", "c", "rustc"] {
            let dot = dir.path().join(format!("{backend}.dot"));
            let dot_arg = dot.to_str().expect("utf-8 path");
            // no --cpu: the flags take the check to the CPU themselves
            let mut args = vec![
                "check",
                spec,
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--coverage",
                "--dump-dot",
                dot_arg,
                "--json",
            ];
            args.extend_from_slice(flags);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{spec} {flags:?} {backend}");
            assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            assert_eq!(out.status.code(), Some(code), "{at}: {v}");
            assert_eq!(verdict(&v), verdict(&plain), "{at}");
            let text = std::fs::read_to_string(&dot).expect("the dump");
            seen.push((backend, text, coverage_rows(&v)));
        }
        let (_, dot, rows) = seen.last().expect("three backends");
        assert!(
            dot.contains("style = filled"),
            "{spec} {flags:?}: a dump with its initial states"
        );
        for (backend, d, r) in &seen {
            assert_eq!(
                d, dot,
                "{spec} {flags:?}: {backend}'s dump differs from rustc's"
            );
            assert_eq!(r, rows, "{spec} {flags:?}: {backend}'s coverage differs");
        }
    }
}

/// A successor that fails to evaluate stops the dump where TLC stops, after the steps the
/// actions tried before it built, on every CPU backend: the model ABI's backends report each
/// failure in its place among the successors, and count every one, so none is taken for a
/// successor the CONSTRAINT pruned
#[test]
fn evaluation_failures_stop_the_dump_in_order_on_every_cpu_backend() {
    // FailOrder: A, then two actions that divide by zero, then B. OverflowRepeat: A builds
    // x = 1 once before Bad fails and B builds it three more times, so one copy is written.
    // Prefix: A and B build x = 1 before Bad fails and C three times after, so A's and B's
    // steps are written
    let dir = tempfile::tempdir().expect("temp dir");
    for name in ["FailOrder", "OverflowRepeat", "Prefix"] {
        let spec = format!("cli/tests/specs/{name}.tla");
        let plain = json(&run(&[
            "check",
            &spec,
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
        ]));
        assert_eq!(plain["result"], "error", "{name}: {plain}");
        let mut tlc = parse_dot(
            &std::fs::read_to_string(
                repo().join(format!("results/tlc/dump/{}.dot", name.to_lowercase())),
            )
            .expect("TLC's dump"),
        );
        tlc.drop_rewritten_steps();
        let mut seen = Vec::new();
        for backend in ["jit", "c", "rustc"] {
            let dot = dir.path().join(format!("{name}-{backend}.dot"));
            let dot_arg = dot.to_str().expect("utf-8 path");
            let out = run(&[
                "check",
                &spec,
                "--cpu-backend",
                backend,
                "--coverage",
                "--dump-dot",
                dot_arg,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {backend}");
            assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            assert_eq!(out.status.code(), Some(75), "{at}: {v}");
            assert_eq!(verdict(&v), verdict(&plain), "{at}");
            assert_eq!(v["coverage_constraint_pruned"], 0, "{at}: {v}");
            let g = parse_dot(&std::fs::read_to_string(&dot).expect("the dump"));
            assert_eq!(g, tlc, "{at}");
            seen.push((backend, coverage_rows(&v)));
        }
        let (_, rows) = seen.last().expect("three backends");
        for (backend, r) in &seen {
            assert_eq!(r, rows, "{name}: {backend}'s coverage differs from rustc's");
        }
    }
}
