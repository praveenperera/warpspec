//! `warpspec check` end to end: the generator, the cached runner build and the search on the
//! CPU, and on macOS the Metal backend, compared against TLC's counts and exit codes

#[path = "support/harness.rs"]
mod harness;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Mutex;
use std::time::Instant;

use serde_json::Value;

use harness::{
    AUTO_COLD, SelectCpu, below_heading, cache_dir, closing, counts, json, repo, run, stdout,
    target, tier0, warpspec,
};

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
    // the report has the verdict and the counts, and `--json` the depth and the threads
    assert_eq!(
        text.strip_prefix(&format!(
            "warpspec {}: checking EWD998.tla with EWD998_N3_safety.cfg on the CPU (8 threads) \
             with the Cranelift JIT\n",
            env!("CARGO_PKG_VERSION")
        ))
        .unwrap_or_else(|| panic!("{text}")),
        "No error has been found.\n11238019 states generated, 1520618 distinct states found, \
         0 states left on queue.\n"
    );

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
    let spill = &v["runner"]["index"];
    assert!(spill["flushes"].as_u64().expect("flushes") > 100, "{v}");
    assert!(spill["file_runs"].as_u64().expect("file runs") > 0, "{v}");
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

#[test]
fn fan_fill_spill_to_files_keeps_tlc_counts() {
    // TLC generates 1,024 initial states, then 300 successors per root and one self-loop per leaf
    let dir = tempfile::tempdir().unwrap();
    for (cpu, table) in harness::active_rows(
        [
            ("jit", &["--compact", "1024"][..]),
            ("rustc", &["--fp128"]),
            ("jit", &["--no-dense-bitmap"]),
        ],
        |row| row.0,
    ) {
        let args = [
            "check",
            "tests/specs/FanFill.tla",
            "--cpu-backend",
            cpu,
            "--threads",
            "4",
            "--json",
            "--spill",
            dir.path().to_str().unwrap(),
            "--spill-ram",
            "64K",
        ];
        let out = run(&[&args[..], table].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["cpu_backend"], cpu);
        assert_eq!(counts(&v), (308_224, 615_424, 2));
        let index = &v["runner"]["index"];
        assert_eq!(index["kind"], "spill");
        assert!(index["flushes"].as_u64().unwrap() > 100, "{v}");
        assert!(index["file_runs"].as_u64().unwrap() > 0, "{v}");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 0);
    }
}

/// A frontier of wide states spills in chunks and batches a byte budget sizes, not a count of
/// states: the one state has 20,000 successors of 3 KiB each, which chunks of an eighth of the
/// 2^27-slot level table and batches of at least 65,536 misses held in host memory whole,
/// about 200 MiB past the plain search's peak
#[test]
fn a_wide_frontier_spills_within_a_byte_budget() {
    // thirteen functions whose entries all vary and need 31 bits. Of WideFan's function of 1,024
    // keys only the entry that varies is stored
    let vars: Vec<String> = (1..=13).map(|v| format!("v{v}")).collect();
    let init: String = vars
        .iter()
        .map(|v| format!("        /\\ {v} = Wide(0)\n"))
        .collect();
    let next: String = vars
        .iter()
        .map(|v| format!(" /\\ {v}' = Wide(n)"))
        .collect();
    let tla = format!(
        "---- MODULE WideSpan ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, {}\n\
         Wide(n) == [i \\in 1..64 |-> 100000 * n + i]\n\
         Init == /\\ x = 0\n{init}\
         Next == /\\ x = 0\n        \
         /\\ \\E n \\in 1..20000 : x' = n{next}\n====\n",
        vars.join(", "),
    );
    let files = tempfile::tempdir().expect("a temporary directory");
    let spec = files.path().join("WideSpan.tla");
    std::fs::write(&spec, tla).expect("write the spec");
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    let spec = spec.to_str().expect("utf-8");
    let dir = target().join("spill-wide");
    std::fs::create_dir_all(&dir).expect("spill dir");
    let check = |spec: &str, bytes: u64, extra: &[&str]| {
        let base = [
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--json",
        ];
        let (out, peak) = run_measured(&[&base[..], extra].concat());
        let v = json(&out);
        // TLC 2026.11.28: 20,001 states generated, 20,001 distinct, depth 2
        assert_eq!(out.status.code(), Some(0), "{extra:?}: {v}");
        assert_eq!(counts(&v), (20_001, 20_001, 2), "{extra:?}: {v}");
        let words = v["compile"]["state"]["words"]
            .as_u64()
            .expect("the state width");
        assert!(8 * words >= bytes, "a state of {bytes} bytes: {v}");
        (v, peak)
    };
    let dir_name = dir.to_str().expect("utf-8");
    let spilling = [
        "--compact",
        "65536",
        "--spill",
        dir_name,
        "--spill-ram",
        "64K",
    ];
    for (spec, bytes) in [(spec, 3 << 10), ("tests/specs/WideFan.tla", 8)] {
        let (_, plain) = check(spec, bytes, &[]);
        let (spilled, peak) = check(spec, bytes, &spilling);
        let index = &spilled["runner"]["index"];
        assert_eq!(index["kind"], "spill", "{spilled}");
        assert!(index["flushes"].as_u64().expect("flushes") > 0, "{spilled}");
        assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
        // only Linux's resident set leaves out what the system has compressed or reclaimed late
        if cfg!(target_os = "linux") {
            assert!(
                peak < plain + (160 << 20),
                "spilled peak RSS {peak} beside the plain search's {plain}"
            );
        }
    }
}

/// Runs warpspec with `args`, returning its output and its peak resident set in bytes, which
/// only Unix reports (0 elsewhere)
fn run_measured(args: &[&str]) -> (Output, u64) {
    #[cfg(not(unix))]
    return (run(args), 0);
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;

        let files = tempfile::tempdir().expect("a temporary directory");
        let create = |name: &str| std::fs::File::create(files.path().join(name)).expect(name);
        #[expect(
            clippy::zombie_processes,
            reason = "wait4 below reaps the child, for the usage Child::wait drops"
        )]
        let child = warpspec(args)
            .stdin(std::process::Stdio::null())
            .stdout(create("out"))
            .stderr(create("err"))
            .spawn()
            .expect("run warpspec");
        let mut status = 0;
        // SAFETY: a zeroed rusage is a valid value for wait4 to overwrite
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        // SAFETY: both pointers are to live locals, and nothing else waits for the child
        let pid = unsafe { libc::wait4(child.id() as i32, &mut status, 0, &mut usage) };
        assert_eq!(pid, child.id() as i32, "wait for warpspec");
        let read = |name: &str| std::fs::read(files.path().join(name)).expect(name);
        let out = Output {
            status: std::process::ExitStatus::from_raw(status),
            stdout: read("out"),
            stderr: read("err"),
        };
        // Linux counts it in KiB, macOS in bytes
        let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
        (out, usage.ru_maxrss as u64 * unit)
    }
}

/// The runner `warpspec check --build-only` builds for `spec`, and its one model's name, which
/// the runner lists when asked for a model it does not have
fn built_runner(spec: &str) -> (PathBuf, String) {
    // one build for each spec, however often a test runs it
    static BUILT: Mutex<BTreeMap<String, (PathBuf, String)>> = Mutex::new(BTreeMap::new());
    if let Some(found) = BUILT.lock().expect("built runners").get(spec) {
        return found.clone();
    }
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
    assert_eq!(v["result"], "built", "{v}");
    let runner = Path::new(v["cache"]["dir"].as_str().expect("a cache dir")).join("runner");
    let unknown = Command::new(&runner)
        .args(["gen-cpu-bfs", "--model", "?"])
        .output()
        .expect("run the runner");
    let said = String::from_utf8_lossy(&unknown.stderr).into_owned();
    let (_, names) = said.split_once("; have ").expect(&said);
    // the report may end in a color code
    let model = names.split(['\u{1b}', '\n']).next().expect("a model");
    let found = (runner, model.trim().to_owned());
    BUILT
        .lock()
        .expect("built runners")
        .insert(spec.to_owned(), found.clone());
    found
}

/// The rustc runner is compiled only into the cache, so with the cache off `--build-only`
/// says it built nothing, while the JIT compiles without one and a kept runner is usable
#[test]
fn a_build_with_the_cache_off_never_claims_a_rustc_runner() {
    let spec = "tests/specs/WidenCount.tla";
    let build = |backend: &str| {
        let out = run(&[
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            backend,
            "--build-only",
            "--cache-max",
            "0",
            "--json",
        ]);
        (out.status.code(), json(&out))
    };
    let (code, v) = build("rustc");
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    let (code, v) = build("jit");
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["result"], "built", "{v}");
    let (runner, model) = built_runner(spec);
    assert!(runner.is_file(), "{}", runner.display());
    assert!(!model.is_empty());
}

/// Asserts a check stopped with the `kind` of error naming `why` and gave no part of an answer.
/// `at` names the check
fn assert_stopped(at: &str, out: &Output, v: &Value, (kind, why): (&str, &str)) {
    assert_eq!(out.status.code(), Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains(why), "{at}: {v}");
    for part in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "simulation",
        "violation",
        "trace",
        "lasso_trace",
    ] {
        assert!(v[part].is_null(), "{part}: {at}: {v}");
    }
}

/// Asserts that the compiled backends asked for by name stop on `spec` for `why` and answer
/// nothing, while the default check goes on to the interpreter and gives TLC's exit `code` and
/// its distinct states, states generated and depth. Returns the default check's report
fn declined_then_answered(spec: &str, why: (&str, &str), code: i32, tlc: (u64, u64, u64)) -> Value {
    declined_then_answered_with(&[spec], why, code, tlc)
}

/// [`declined_then_answered`] for a spec checked with the cfg and flags in `args`
fn declined_then_answered_with(
    args: &[&str],
    why: (&str, &str),
    code: i32,
    tlc: (u64, u64, u64),
) -> Value {
    let check = |backend: &str| {
        let on = ["--cpu", "--cpu-backend", backend, "--json"];
        let out = run(&[&["check"][..], args, &on].concat());
        let v = json(&out);
        (out, v)
    };
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (out, v) = check(backend);
        assert_stopped(&format!("{args:?} {backend}"), &out, &v, why);
        assert_eq!(v["prints"], serde_json::json!([]), "{backend}: {v}");
    }
    let (out, v) = check("auto");
    assert_eq!(out.status.code(), Some(code), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), tlc, "{v}");
    v
}

/// What a `gen-cpu-bfs` of `spec`'s runner gives with `args`
fn runner_bfs_output(spec: &str, args: &[&str]) -> Output {
    let (runner, model) = built_runner(spec);
    Command::new(runner)
        .args([
            "gen-cpu-bfs",
            "--model",
            &model,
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

/// An empty directory under the target directory for the spill files of one check
fn spill_dir(name: &str) -> PathBuf {
    let dir = target().join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("spill dir");
    dir
}

#[test]
fn symmetry_copies_of_visited_states_pass_unchecked_after_a_spill() {
    // the wrapped state breaks Inv, but its orbit's representative is Init's state, which a
    // run already holds once the search has spilled, so TLC never checks it. SymWrap.cfg's 41
    // states fit the least budget, and 401 do not
    let cfg_dir = tempfile::tempdir().expect("a temporary directory");
    let long = cfg_dir.path().join("SymWrapLong.cfg");
    let short = repo().join("tests/specs/SymWrap.cfg");
    let text = std::fs::read_to_string(&short).expect("the cfg");
    assert!(text.contains("N = 40\n"), "{text}");
    std::fs::write(&long, text.replace("N = 40\n", "N = 400\n")).expect("write the cfg");
    let (short, long) = (
        short.to_str().expect("utf-8"),
        long.to_str().expect("utf-8"),
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for threads in ["1", "4"] {
            // --auto-ram spills into the temporary directory
            let dir = spill_dir(&format!("symwrap-spill-{backend}-{threads}"));
            let passes = |cfg: &str, tlc: (u64, u64, u64), extra: &[&str]| {
                let base = [
                    "check",
                    "tests/specs/SymWrap.tla",
                    cfg,
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    threads,
                    "--json",
                ];
                let out = warpspec(&[&base[..], extra].concat())
                    .env("TMPDIR", &dir)
                    .output()
                    .expect("run warpspec");
                let v = json(&out);
                let at = format!("{backend} {threads} {cfg} {extra:?}");
                assert_eq!(out.status.code(), Some(0), "{at}: {v}");
                assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                assert_eq!(counts(&v), tlc, "{at}: {v}");
                assert_eq!(
                    std::fs::read_dir(&dir).expect("spill dir").count(),
                    0,
                    "{at}"
                );
                v
            };
            for (cfg, tlc) in [(short, (41, 42, 41)), (long, (401, 402, 401))] {
                passes(cfg, tlc, &["--slots", "1024"]);
            }
            for ram in ["256", "1K", "4K"] {
                passes(short, (41, 42, 41), &["--auto-ram", ram]);
                let v = passes(long, (401, 402, 401), &["--auto-ram", ram]);
                let index = &v["runner"]["index"];
                assert_eq!(index["kind"], "spill", "{v}");
                assert!(index["flushes"].as_u64().expect("flushes") > 0, "{v}");
            }
        }
    }
}

/// 80,000 initial states share one VIEW, and the check counts each one generated, as TLC does
/// (80,001 generated, 1 distinct)
#[test]
fn initial_states_sharing_a_view_cost_one_state_without_temporal_properties() {
    for backend in crate::harness::active_backends(&["jit", "rustc", "auto", "interp"]) {
        let spec = "tests/specs/ViewPressure.tla";
        let out = run(&["check", spec, "--cpu", "--cpu-backend", backend, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 80_001, 1), "{backend}: {v}");
    }
}

#[test]
fn a_model_that_writes_registers_is_never_searched_out_of_order() {
    // one state's 1,024 successors, and a level's last state's 4,096: a compiled search moves
    // them to a table or a spill tier that checks them later than Next made them, where the
    // registers have changed, so it is granted no effects and declines the model
    for (spec, want) in [
        ("tests/specs/RegisterFan.tla", (1_025, 2_049, 2)),
        ("tests/specs/LevelEndFan.tla", (4_099, 8_196, 3)),
    ] {
        declined_then_answered(
            spec,
            ("generation", "the compilation is granted no effects"),
            0,
            want,
        );
    }
}

/// A run keeps TLC's counts within a memory budget its states outgrow, whether a one-word model
/// keeps a bitmap of them or the table they would fill sorts them into runs, on one worker and
/// on four. LevelEndSpill passes its budget only as its widest level ends
#[test]
fn a_small_memory_budget_keeps_tlcs_counts() {
    for (spec, ram, want) in [
        ("tests/specs/DenseSpill.tla", "16K", (8_192, 262_145, 4)),
        ("tests/specs/LevelEndSpill.tla", "6K", (4_097, 8_177, 3)),
    ] {
        for threads in ["1", "4"] {
            for dense in [true, false] {
                let at = format!("{spec} --threads {threads} dense {dense}");
                let dir = spill_dir("budget-spill");
                let mut args = vec![
                    "--threads",
                    threads,
                    "--auto-ram",
                    ram,
                    "--auto-spill-dir",
                    dir.to_str().expect("utf-8"),
                ];
                if !dense {
                    args.push("--no-dense-bitmap");
                }
                let (ok, v) = runner_bfs(spec, &args);
                assert!(ok, "{at}: {v}");
                assert_eq!(runner_counts(&v), want, "{at}: {v}");
                let kind = if dense { "bitmap" } else { "spill" };
                assert_eq!(v["extra"]["index"]["kind"], kind, "{at}: {v}");
                let left = std::fs::read_dir(&dir).expect("spill dir").count();
                assert_eq!(left, 0, "{at}");
            }
        }
    }
}

/// Under a VIEW several states share a key and only the first found is checked, which a run
/// past its budget still tells apart. TLC on ViewHistory: 7 states generated, 4 distinct,
/// depth 4
#[test]
fn a_view_run_spills_with_tlcs_counts() {
    let dir = spill_dir("view-spill");
    let budget = [
        "--auto-ram",
        "128",
        "--auto-spill-dir",
        dir.to_str().expect("utf-8"),
    ];
    for (extra, kind) in [(&budget[..], "spill"), (&[][..], "narrow")] {
        let args = [&["--threads", "4"][..], extra].concat();
        let (ok, v) = runner_bfs("specs/regress/ViewHistory.tla", &args);
        assert!(ok, "{v}");
        assert_eq!(runner_counts(&v), (4, 7, 4), "{v}");
        assert_eq!(v["extra"]["index"]["kind"], kind, "{v}");
    }
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

#[test]
fn a_printing_model_is_never_spilled_out_of_order() {
    // spilling expands a batch before checking its new states' invariants, which would print
    // Next's PrintT calls ahead of Inv's PrintT calls
    let v = declined_then_answered(
        "tests/specs/SpillPrint.tla",
        ("generation", "unsupported effect: "),
        0,
        (5, 5, 3),
    );
    assert_eq!(v["prints"].as_array().map(Vec::len), Some(7), "{v}");
}

#[test]
fn check_auto_ram_reaches_the_cpu_search_and_skips_tier0() {
    // `--auto-ram` configures the compiled CPU search's budget (never silently bypassed by tier 0)
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "specs/regress/ViewHistory.tla",
            "--cpu-backend",
            backend,
            "--auto-ram",
            "128",
            "--json",
        ]);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{backend}: {stderr}");
        let v = json(&out);
        assert_eq!(counts(&v), (4, 7, 4), "{backend}: {v}");
        assert_eq!(v["runner"]["index"]["kind"], "spill", "{backend}: {v}");
    }

    // --auto-ram conflicts with the fixed table and compact flags, and needs a CPU search
    for bad in [
        &[
            "check",
            "tests/specs/MultiLabel.tla",
            "--auto-ram",
            "1M",
            "--slots",
            "1024",
        ][..],
        &[
            "check",
            "tests/specs/MultiLabel.tla",
            "--auto-ram",
            "1M",
            "--compact",
            "1024",
        ][..],
    ] {
        let out = run(bad);
        assert!(!out.status.success(), "{bad:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("cannot be used with"), "{bad:?}: {stderr}");
    }
    let spec = "tests/specs/MultiLabel.tla";
    let out = run(&["check", spec, "--auto-ram", "1M", "--gpu", "--json"]);
    let v = json(&out);
    let why = ("runner", "--auto-ram requires a CPU search");
    assert_stopped("--gpu", &out, &v, why);
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
}

/// A pruned successor can fail after the visited table has flushed to disk
#[test]
fn a_continued_search_keeps_a_pruned_failure_through_a_spill() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Spill.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Spill ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 501
Keep == x < 500
Inv == x < 500
====
",
    )
    .unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init NEXT Next CONSTRAINT Keep INVARIANT Inv CHECK_DEADLOCK FALSE",
    )
    .unwrap();
    let spill = dir.path().join("spill");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--spill",
            spill.to_str().unwrap(),
            "--spill-ram",
            "512",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["runner"]["index"]["kind"], "spill");
        assert!(v["runner"]["index"]["flushes"].as_u64().unwrap() > 0);
        assert_eq!(counts(&v), (500, 501, 500));
        assert_eq!(v["violations"][0]["name"], "Inv");
        assert_eq!(v["violations"][0]["states"], 1);
        assert_eq!(v["trace"][500]["pruned"], true);
        assert_eq!(v["trace"][500]["vars"]["x"], 500);
        assert_eq!(std::fs::read_dir(&spill).unwrap().count(), 0);
    }
}

/// The pruned Assert raises before the successor can enter the queue
#[test]
fn continued_search_keeps_a_pruned_assertion_failure() {
    for backend in ["auto", "interp"] {
        let out = run(&[
            "check",
            "tests/specs/ContinueSpill.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(14), "{v}");
        assert_eq!(harness::continued_counts(&v), (500, 501, 500));
        assert_eq!(harness::continued_stop(&v)["queue"], 0);
        assert_eq!(v["error"]["invariant"], "Inv");
        assert_eq!(v["violations"][0]["kind"], "evaluation");
        assert_eq!(v["violations"][0]["depth"], 501);
        assert_eq!(v["trace"][500]["pruned"], true);
        assert_eq!(v["trace"][500]["vars"]["x"], 500);
    }
}

#[test]
fn a_register_writers_successor_is_checked_as_next_generates_it() {
    // x = 17 sets the register Inv reads on x = 16, so Inv is false only where x = 16 is
    // checked before Next goes on, which TLC does and a table with no room for it would not
    let v = declined_then_answered(
        "tests/specs/RegisterRoom.tla",
        ("generation", "unsupported effect: "),
        12,
        (17, 17, 2),
    );
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(v["trace"][1]["vars"]["x"], 16, "{v}");
}

#[test]
fn inits_later_error_stops_the_check() {
    // Init's x = 0 passes Inv, then its second branch divides by zero, where TLC stops (exit
    // 75): a compiled search keeps the states Init made and must not expand Next from them
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let spec = "tests/specs/tlc/InitFaultPasses.tla";
        let out = run(&["check", spec, "--cpu", "--cpu-backend", backend, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{backend}: {v}");
        assert_eq!(counts(&v), (1, 1, 1), "{backend}: {v}");
    }
}

#[test]
fn symmetry_keeps_inits_first_state_of_an_orbit_on_any_thread_count() {
    // Init lists x = a first in each orbit, and only x = b has a second successor
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for threads in ["1", "8"] {
            for table in [&[][..], &["--slots", "4096"][..]] {
                let mut args = vec![
                    "check",
                    "tests/specs/SymInitWide.tla",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    threads,
                    "--json",
                ];
                args.extend_from_slice(table);
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(0), "{args:?}: {v}");
                assert_eq!(v["cpu_backend"], backend, "{args:?}: {v}");
                assert_eq!(counts(&v), (600, 1800, 1), "{args:?}: {v}");
            }
        }
    }
}

#[test]
fn a_full_level_table_checks_only_new_successors() {
    // a level table of one slot holds one of the last state's two successors: the other is the
    // copy of Init's state that breaks Inv, and a visited state stands for it, so the copy takes
    // no room and is never checked
    let dir = spill_dir("symfan-spill");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for slots in ["64", "1"] {
            let out = run(&[
                "check",
                "tests/specs/SymFan.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "2",
                "--compact",
                "16",
                "--slots",
                slots,
                "--spill",
                dir.to_str().expect("utf-8"),
                "--spill-ram",
                "0",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {slots}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{v}");
            assert_eq!(counts(&v), (7, 9, 7), "{backend} {slots}: {v}");
            assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
        }
    }
}

#[test]
fn a_failing_spill_level_never_checks_a_copy_of_a_state_it_reached() {
    // depth 1 breaks Second first and then reaches more states than its table holds, the last a
    // SYMMETRY copy of one far back that breaks First; TLC drops the copy and reports Second
    let dir = spill_dir("withheldcopy-spill");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for threads in ["1", "4"] {
            let out = run(&[
                "check",
                "tests/specs/WithheldCopy.tla",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                threads,
                "--skip-liveness",
                "--compact",
                "16",
                "--slots",
                "2048",
                "--spill",
                dir.to_str().expect("utf-8"),
                "--spill-ram",
                "0",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{v}");
            assert_eq!(v["cpu_backend"], backend, "{v}");
            assert_eq!(v["violation"]["property"], "Second", "{v}");
            assert_eq!(counts(&v), (1101, 1101, 2), "{v}");
            let trace: Vec<&Value> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| &s["vars"])
                .collect();
            let want = |j| serde_json::json!({"x": "a", "p": 1, "j": j});
            assert_eq!(trace, [&want(0), &want(1)], "{v}");
            assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
        }
    }
}

#[test]
fn a_full_table_hands_a_step_property_to_the_liveness_pass() {
    // two slots hold fewer states than the three the spec has. A search that checks a step
    // PROPERTY is not bounded by --slots on any CPU backend, nor on tier 0, and one that
    // checks only an invariant is
    let backends = harness::active_backends(&["auto", "jit", "rustc", "interp"])
        .into_iter()
        .map(Some);
    for backend in backends.chain([None]) {
        let label = backend.unwrap_or("tier0");
        let check = |cfg: &str| {
            let mut args = vec![
                "check",
                "tests/specs/StepSlots.tla",
                cfg,
                "--cpu",
                "--slots",
                "2",
                "--json",
            ];
            let out = match backend {
                Some(backend) => {
                    args.extend(["--cpu-backend", backend]);
                    run(&args)
                }
                None => tier0(&args)
                    .arg("--no-cache")
                    .output()
                    .expect("run warpspec"),
            };
            (out.status.code(), json(&out))
        };
        let (code, v) = check("tests/specs/StepSlots.cfg");
        assert_eq!(code, Some(13), "{label}: {v}");
        assert_eq!(v["violation"]["property"], "StepOK", "{label}: {v}");
        let xs: Vec<u64> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["vars"]["x"].as_u64().expect("x"))
            .collect();
        assert_eq!(xs, [0, 1, 2], "{label}: {v}");

        let (code, v) = check("tests/specs/StepSlotsFine.cfg");
        assert_eq!(code, Some(0), "{label}: {v}");
        assert_eq!(v["stats"]["distinct"], 3, "{label}: {v}");
        if let Some("jit" | "rustc") = backend {
            assert_eq!(v["cpu_backend"], label, "{v}");
        }

        let (code, v) = check("tests/specs/StepSlotsInv.cfg");
        assert_eq!(code, Some(1), "{label}: {v}");
        assert_eq!(v["result"], "stopped", "{label}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{label}: {v}");
    }
}

#[test]
fn a_step_property_under_symmetry_matches_tlc_on_any_worker_count() {
    // the workers race to insert the state each orbit keeps, yet the steps a [][A]_v PROPERTY
    // is checked on, and the verdict and counts, are TLC's with one worker and with several
    for (spec, cfg, want) in [
        (
            "tests/specs/StepSlots.tla",
            "tests/specs/StepSlotsFine.cfg",
            (3, 4, 3),
        ),
        (
            "specs/regress/SymFactor.tla",
            "specs/regress/SymFactor.cfg",
            (280, 1961, 13),
        ),
    ] {
        for backend in ["jit", AUTO_COLD] {
            for threads in ["1", "4"] {
                let out = run(&[
                    "check",
                    spec,
                    cfg,
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    threads,
                    "--json",
                ]);
                let v = json(&out);
                let at = format!("{cfg} {backend} {threads}");
                assert_eq!(out.status.code(), Some(0), "{at}: {v}");
                assert_eq!(counts(&v), want, "{at}: {v}");
            }
        }
    }
}

/// What TLC reports: a pass with (distinct, generated, depth) or a failed invariant, or, for
/// a control run, a search stopped on a full buffer
#[derive(Clone, Copy, Debug)]
enum Verdict {
    Passes((u64, u64, u64)),
    Fails(&'static str),
    Overflows,
}

/// One spec of `compact_and_spill_check_invariants_only_on_new_orbits`
#[derive(Clone, Copy)]
struct OrbitCase {
    spec: &'static str,
    cfg: &'static str,
    /// The flags that bound the CPU's compact search
    cpu: &'static [&'static str],
    /// The states that bound the GPU's
    gpu: Option<u64>,
    /// The verdict of the exact search, and of the compact and spill searches
    exact: Verdict,
    compact: Verdict,
}

/// The flags that keep one state's five successors from fitting the CPU's compact search
const CPU_TIGHT: &[&str] = &["--slots", "4"];
/// The same for the GPU's: the states Metal's candidate buffer holds, or CUDA's level table and,
/// under SYMMETRY, its candidate buffer
#[cfg(all(target_os = "macos", feature = "metal"))]
const GPU_TIGHT: Option<u64> = Some(2);
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const GPU_TIGHT: Option<u64> = Some(4);
/// The flags that keep one state's three successors from fitting, with the CPU's states
/// expanded in Init's order, as one TLC worker does
const CPU_TIGHTER: &[&str] = &["--slots", "2", "--threads", "1"];
const GPU_TIGHTER: Option<u64> = Some(2);

/// The compact set and the spill tier forget which member of an orbit they hold, so a search
/// over them checks a successor's invariants only once they have dropped the states they hold:
/// SymWrap's last state is a SYMMETRY copy of Init's that breaks Inv, which TLC never checks.
/// Under SymWrapSpill Init's orbit is in a file run by then, which the spill tier reads back.
/// A new orbit that breaks an invariant still fails (SymAsymBad), and so does one state whose
/// successors overflow the CPU's bounded buffers, on the ones it kept rather than on the full
/// buffer (WideViol), which without the invariant the same flags fill (WideViolTypeOK). Metal's
/// search gives no verdict on a full buffer. Under a SYMMETRY a full buffer that dropped a
/// successor stops the search on the full buffer, since a later copy of it is no new orbit,
/// never on an invariant the copy breaks (OverflowOrbit).
/// The exact, compact and spill searches all give TLC's verdict
#[test]
fn compact_and_spill_check_invariants_only_on_new_orbits() {
    cpu_orbit_checks("jit");
}

/// `compact_and_spill_check_invariants_only_on_new_orbits` on the rustc runner
#[test]
fn compact_and_spill_check_invariants_only_on_new_orbits_on_rustc() {
    for backend in harness::active_backends(&["rustc"]) {
        cpu_orbit_checks(backend);
    }
}

/// Nothing in the orbit cases keeps their compact and spill searches off a GPU, and saying so
/// needs no device and writes nothing
#[test]
fn compact_and_spill_of_orbits_are_eligible_on_a_gpu() {
    let dir = spill_dir("compact-sym-defer-eligible");
    for c in &orbit_cases() {
        for size in [ORBIT_COMPACT, &orbit_spill(&dir)] {
            let out = run(&[
                &["check", c.spec, c.cfg, "--gpu-report", "--json"][..],
                size,
            ]
            .concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{} {size:?}: {v}", c.cfg);
            assert_eq!(v["eligible"], true, "{} {size:?}: {v}", c.cfg);
            assert_eq!(
                v["blockers"],
                serde_json::json!([]),
                "{} {size:?}: {v}",
                c.cfg
            );
        }
    }
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

/// `compact_and_spill_check_invariants_only_on_new_orbits` on CUDA's direct PTX and NVRTC.
/// Metal's is in `metal::`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
fn compact_and_spill_on_cuda_check_invariants_only_on_new_orbits() {
    gpu_orbit_checks();
}

/// Buckets enough for the 601 states of SymWrapSpill
const ORBIT_COMPACT: &[&str] = &["--compact", "128"];

/// Too few of them, spilling into `dir` with no memory for the runs
fn orbit_spill(dir: &Path) -> Vec<&str> {
    let dir = dir.to_str().expect("utf-8");
    vec!["--compact", "64", "--spill", dir, "--spill-ram", "0"]
}

fn orbit_cases() -> [OrbitCase; 6] {
    let case = |spec, cfg, (cpu, gpu), exact, compact| OrbitCase {
        spec,
        cfg,
        cpu,
        gpu,
        exact,
        compact,
    };
    let open: (&[&str], Option<u64>) = (&[], None);
    let tight = (CPU_TIGHT, GPU_TIGHT);
    let tighter = (CPU_TIGHTER, GPU_TIGHTER);
    [
        case(
            "tests/specs/SymWrap.tla",
            "tests/specs/SymWrap.cfg",
            open,
            Verdict::Passes((41, 42, 41)),
            Verdict::Passes((41, 42, 41)),
        ),
        case(
            "tests/specs/SymWrap.tla",
            "tests/specs/SymWrapSpill.cfg",
            open,
            Verdict::Passes((601, 602, 601)),
            Verdict::Passes((601, 602, 601)),
        ),
        case(
            "tests/specs/SymAsymBad.tla",
            "tests/specs/SymAsymBad.cfg",
            open,
            Verdict::Fails("Inv"),
            Verdict::Fails("Inv"),
        ),
        case(
            "tests/specs/WideViol.tla",
            "tests/specs/WideViol.cfg",
            tight,
            Verdict::Fails("Inv"),
            Verdict::Fails("Inv"),
        ),
        case(
            "tests/specs/WideViol.tla",
            "tests/specs/WideViolTypeOK.cfg",
            tight,
            Verdict::Passes((6, 31, 2)),
            Verdict::Overflows,
        ),
        case(
            "tests/specs/OverflowOrbit.tla",
            "tests/specs/OverflowOrbit.cfg",
            tighter,
            Verdict::Passes((5, 6, 2)),
            Verdict::Overflows,
        ),
    ]
}

/// Asserts that the check `what` names ended as `want`, and returns its report
fn assert_orbit(what: &str, out: &Output, want: Verdict) -> Value {
    let v = json(out);
    match want {
        Verdict::Passes(c) => {
            assert_eq!(out.status.code(), Some(0), "{what}: {v}");
            assert_eq!(counts(&v), c, "{what}: {v}");
        }
        Verdict::Fails(inv) => {
            assert_eq!(out.status.code(), Some(12), "{what}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{what}: {v}");
        }
        Verdict::Overflows => {
            assert_eq!(out.status.code(), Some(1), "{what}: {v}");
            assert_eq!(v["result"], "stopped", "{what}: {v}");
            assert_eq!(v["error"]["kind"], "capacity", "{what}: {v}");
        }
    }
    v
}

fn cpu_orbit_checks(backend: &str) {
    let dir = spill_dir(&format!("compact-sym-defer-{backend}"));
    let spilled = orbit_spill(&dir);
    for c in &orbit_cases() {
        // the compiler proves no bound on SymWrapSpill's counter, so --int-bits gives its width
        let base = [
            "check",
            c.spec,
            c.cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--int-bits",
            "16",
            "--json",
        ];
        let check = |extra: &[&str], want| {
            let args = [&base[..], extra].concat();
            let v = assert_orbit(&format!("{args:?}"), &run(&args), want);
            assert_eq!(v["cpu_backend"], backend, "{args:?}: {v}");
            v
        };
        check(&[], c.exact);
        check(&[c.cpu, ORBIT_COMPACT].concat(), c.compact);
        let v = check(&[c.cpu, &spilled].concat(), c.compact);
        // Init's orbit left memory with the first 512 states, so a file run drops the
        // wrapped state
        if c.cfg.ends_with("SymWrapSpill.cfg") {
            let index = &v["runner"]["index"];
            assert_eq!(index["kind"], "spill", "{v}");
            assert!(index["file_runs"].as_u64().expect("file runs") > 0, "{v}");
        }
        assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
    }
}

/// The compact and spill searches of `orbit_cases` on each GPU backend this machine runs:
/// Metal, or CUDA's direct PTX and NVRTC, on the model the check compiles
fn gpu_orbit_checks() {
    let dir = spill_dir("compact-sym-defer-gpu");
    device_orbit_checks(&dir);
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

/// The repository file at `path`
fn source(path: &str) -> String {
    std::fs::read_to_string(repo().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

#[cfg(all(target_os = "macos", feature = "metal"))]
fn device_orbit_checks(dir: &Path) {
    use metal_fixture::{compact_options, package};

    for c in &orbit_cases() {
        let name = Path::new(c.spec).file_stem().and_then(|n| n.to_str());
        let name = name.expect("a module name");
        let art = package(name, &source(c.spec), &source(c.cfg), Some(16))
            .runnable_gpu(warpspec_lir::Dialect::Msl)
            .unwrap_or_else(|e| panic!("{}: {e}", c.cfg));
        for (buckets, spill) in [(128, None), (64, Some((dir, 0)))] {
            let mut opts = compact_options(buckets, spill);
            let at = format!("{} spill {}", c.cfg, spill.is_some());
            if let Some(states) = c.gpu {
                let roomy = (opts.chunk, opts.cands);
                (opts.chunk, opts.cands) = (states, states);
                // a full buffer hides which failure comes first from the search itself, even
                // where one of the successors it kept breaks Inv, and one with room for them
                // all fails
                if matches!(c.compact, Verdict::Fails(_)) {
                    let (end, _) = metal::compact_end(&art, &opts);
                    assert!(matches!(end, metal::End::Full(_)), "{at}: {end:?}");
                    (opts.chunk, opts.cands) = roomy;
                }
            }
            let (end, report) = metal::compact_end(&art, &opts);
            match c.compact {
                Verdict::Passes(want) => assert_eq!(end, metal::End::Passes(want), "{at}"),
                Verdict::Fails(inv) => {
                    assert!(
                        matches!(&end, metal::End::Fails { name, .. } if name == inv),
                        "{at}: {end:?}"
                    );
                }
                Verdict::Overflows => {
                    assert!(matches!(end, metal::End::Full(_)), "{at}: {end:?}");
                }
            }
            // a read of the file run that holds Init's orbit drops the wrapped state, not the
            // hot tier
            if spill.is_some() && c.cfg.ends_with("SymWrapSpill.cfg") {
                let s = report.expect("the spill tier's report");
                assert!(s["file_runs"].as_u64().expect("file runs") > 0, "{at}: {s}");
                assert!(s["found_in_runs"].as_u64().expect("found") > 0, "{at}: {s}");
            }
        }
    }
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn device_orbit_checks(dir: &Path) {
    use cuda_fixture::device::CudaCompiler;
    use warpspec_abi::ERR_INVARIANT;
    use warpspec_cuda::{Program, search};
    use warpspec_gpu::LevelStop;
    use warpspec_lir::admission::Admitted;

    let dev = cuda_fixture::device();
    for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        for c in &orbit_cases() {
            let model = cuda_model(&[c.spec, c.cfg], Some(16));
            let kernels =
                cuda_fixture::compile(&dev, compiler, &model, Program::Search, None).unwrap();
            for (buckets, spill) in [(128, None), (64, Some(dir))] {
                let mut opts = cuda_fixture::options(&model);
                let tier = search::CompactOptions {
                    buckets,
                    spill: spill.map(|dir| search::SpillConfig {
                        dir: dir.into(),
                        ram: 0,
                        threads: 1,
                    }),
                };
                if let Some(states) = c.gpu {
                    (opts.slots, opts.max_slots) = (states, states);
                    // a level under SYMMETRY skips the level table, and the candidate buffer,
                    // as long as the frontier, is what bounds it
                    if model.meta().symmetry {
                        (opts.frontier, opts.max_frontier) = (states, states);
                    }
                }
                let at = format!("{compiler:?} {} spill {}", c.cfg, spill.is_some());
                let out = search::compact(Admitted::check(&kernels).unwrap(), &opts, &tier);
                match c.compact {
                    Verdict::Passes(want) => {
                        let out = out.unwrap_or_else(|e| panic!("{at}: {e}"));
                        let t = out.drained().unwrap_or_else(|| panic!("{at}: {out:?}"));
                        assert_eq!((t.distinct, t.gen_all, t.depth), want, "{at}");
                    }
                    Verdict::Fails(inv) => {
                        let out = out.unwrap_or_else(|e| panic!("{at}: {e}"));
                        let stop = out.stop().unwrap_or_else(|| panic!("{at}: no failure"));
                        assert_ne!(stop.err & ERR_INVARIANT, 0, "{at}: {stop:?}");
                        assert_eq!(
                            model.meta().inv_failure(stop.inv),
                            Some(warpspec_abi::InvFailure::Violated(inv.to_string())),
                            "{at}"
                        );
                    }
                    Verdict::Overflows => {
                        let full = match &out {
                            Ok(out) => out.stop().is_some_and(|stop| {
                                matches!(LevelStop::try_from(stop), Ok(LevelStop::Capacity(_)))
                            }),
                            Err(e) => {
                                matches!(e, warpspec_gpu::SearchError::CapacityLimit { .. })
                            }
                        };
                        assert!(full, "{at}: {out:?}");
                    }
                }
            }
        }
    }
}

#[cfg(unix)]
#[test]
fn a_level_that_already_failed_writes_no_spill_file() {
    use std::os::unix::process::CommandExt;

    // Init's fifth state breaks Inv, and the budget holds no more than the start of the level.
    // A spill would write its runs to a file larger than the process may write, and that error
    // would stand in for the violation
    let spec = "tests/specs/WideInitInv.tla";
    let (runner, model) = built_runner(spec);
    let dir = target().join("wideinitinv-spill");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("spill dir");
    let mut cmd = Command::new(runner);
    cmd.args([
        "gen-cpu-bfs",
        "--model",
        &model,
        "--skip-liveness",
        "--no-trace",
    ])
    .args(["--threads", "4", "--auto-ram", "64K", "--auto-spill-dir"])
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
    assert_eq!(std::fs::read_dir(&dir).expect("spill dir").count(), 0);
}

/// A guard of 1500 conjuncts nests the model's IR 1500 deep, which lowering, compiling,
/// cloning and dropping it recurse through; none of that may run on a main thread, whose
/// stack here is 1 MiB, Windows' default, in the CLI or in the runner, nor may the trace's
/// compile. A main thread doing any of it overflows there, while the CLI's argument parsing,
/// which a debug build gives larger frames, still fits
#[cfg(unix)]
#[test]
fn a_deeply_nested_model_checks_and_traces_on_a_small_main_stack() {
    use std::os::unix::process::CommandExt;

    let dir = tempfile::tempdir().expect("a temporary directory");
    // `% (k + 7) # k + 5` keeps each conjunct runtime-valued, so the generator folds none
    let guard: String = (1..=1500)
        .map(|k| format!("        /\\ (x * {k} + y) % {} # {}\n", k + 7, k + 5))
        .collect();
    let spec = dir.path().join("DeepGuard.tla");
    std::fs::write(
        &spec,
        format!(
            "---- MODULE DeepGuard ----\nEXTENDS Naturals\nVARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\nNext ==\n{guard}        \
             /\\ x' = (x + 1) % 3\n        /\\ y' = (y + x) % 5\n\
             Small == x + y < 3\n====\n"
        ),
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("DeepGuard.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Small\n",
    )
    .expect("write the cfg");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check")
        .arg(&spec)
        .args(["--cpu", "--cpu-backend", "jit", "--threads", "1", "--json"])
        .arg("--cache-dir")
        .arg(dir.path().join("cache"))
        .current_dir(repo());
    // SAFETY: setrlimit is a plain system call, safe between fork and exec
    unsafe {
        cmd.pre_exec(|| {
            // the main thread's stack is RLIMIT_STACK at exec, and the CLI's children
            // inherit it
            let small = libc::rlimit {
                rlim_cur: 1 << 20,
                rlim_max: 1 << 20,
            };
            libc::setrlimit(libc::RLIMIT_STACK, &small);
            Ok(())
        });
    }
    let out = cmd.output().expect("run warpspec");
    let v = json(&out);
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["property"], "Small", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{v}");
    assert_eq!(
        v["trace"][2]["vars"],
        serde_json::json!({"x": 2, "y": 1}),
        "{v}"
    );
}

#[test]
fn a_table_grows_within_a_wide_level_promptly() {
    // the level has many times the states the table starts with. The model's word fits a dense
    // bitmap, which never grows, so the table is asked for
    let spec = "tests/specs/FanFill.tla";
    let (ok, v) = runner_bfs(spec, &["--threads", "4", "--no-dense-bitmap"]);
    assert!(ok, "{v}");
    assert_eq!(runner_counts(&v), (308_224, 615_424, 2));
    assert_eq!(v["extra"]["index"]["kind"], "narrow", "{v}");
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

/// A spill directory whose name starts with a dash is a directory, not a flag of the search:
/// the check answers as with any other (TLC: exit 12 on NotSolved)
#[test]
fn a_spill_directory_named_like_a_flag_is_a_directory() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = repo().join("tests/specs/Jugs.tla");
    let out = warpspec(&[
        "check",
        spec.to_str().expect("utf-8 path"),
        "--cpu",
        "--json",
        "--compact",
        "16",
        "--spill=-spill",
    ])
    .current_dir(dir.path())
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["property"], "NotSolved", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(7), "{v}");
}

/// A state dump past the file size limit stops the run with a report, in process as in a
/// runner child: the signal the write raises must not kill `warpspec` before it prints
#[cfg(unix)]
#[test]
fn a_dump_past_the_file_size_limit_still_reports_alike_in_process_and_in_a_runner() {
    use std::os::unix::process::CommandExt;

    let dir = tempfile::tempdir().expect("a temporary directory");
    // 10,000 states, whose dump runs to about 200 KB
    let spec = dir.path().join("Count.tla");
    std::fs::write(
        &spec,
        "---- MODULE Count ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 10000\nTypeOK == x \\in 0..9999\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("Count.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )
    .expect("write the cfg");
    let dump = dir.path().join("states.dump");
    let (spec, dump_arg) = (spec.to_str().expect("utf-8"), dump.to_str().expect("utf-8"));
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let check = ["check", spec, "--cpu", "--cpu-backend", backend, "--json"];
        // the model and its code are cached first, so the limited run writes only the dump
        let warm = run(&[&check[..], &["--build-only"]].concat());
        assert_eq!(warm.status.code(), Some(0), "{}", stdout(&warm));
        let _ = std::fs::remove_file(&dump);
        let mut cmd = warpspec(&[&check[..], &["--dump-states", dump_arg]].concat());
        // SAFETY: setrlimit is a plain system call, safe between fork and exec
        unsafe {
            cmd.pre_exec(|| {
                let limit = libc::rlimit {
                    rlim_cur: 64 << 10,
                    rlim_max: 64 << 10,
                };
                libc::setrlimit(libc::RLIMIT_FSIZE, &limit);
                Ok(())
            });
        }
        let out = cmd.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
    }
}

/// The drivers running in `warpspec` see the `RUST_LIB_BACKTRACE=0` a runner child gets, so
/// the report a search stops on resolves no backtrace when `RUST_BACKTRACE` is set, which in
/// a debug build takes most of a second and longer on a loaded machine
#[cfg(unix)]
#[test]
fn a_violation_in_process_costs_no_backtrace_under_rust_backtrace() {
    let spec = "tests/specs/Jugs.tla";
    let warm = run(&["check", spec, "--cpu", "--json", "--build-only"]);
    assert_eq!(warm.status.code(), Some(0), "{}", stdout(&warm));
    let run_s = |backtrace: &str| {
        let out = warpspec(&["check", spec, "--cpu", "--json"])
            .env_remove("RUST_LIB_BACKTRACE")
            .env("RUST_BACKTRACE", backtrace)
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(v["result"], "violation", "RUST_BACKTRACE={backtrace}: {v}");
        v["timings"]["run_s"].as_f64().expect("run_s")
    };
    let (quiet, asked) = (run_s("0"), run_s("1"));
    assert!(
        asked < quiet + 0.4,
        "run {asked:.3} s with RUST_BACKTRACE=1, {quiet:.3} s without"
    );
}

#[test]
fn invariant_violation_exits_12_and_names_the_invariant() {
    let json_run = run(&["check", "tests/specs/Jugs.tla", "--cpu", "--json"]);
    assert_eq!(json_run.status.code(), Some(12));
    let v = json(&json_run);
    assert_eq!(v["result"], "violation");
    assert_eq!(v["exit_code"], 12);
    assert_eq!(v["violation"]["property"], "NotSolved");
    assert!(v["stats"].is_null());
    // the report has these fields only when --coverage, the dumps and the trace dumps ask
    // for them
    for key in [
        "coverage",
        "coverage_constraint_pruned",
        "dump_dot",
        "dump_states",
        "trace_dumps",
    ] {
        assert!(v.get(key).is_none(), "{key} in {v}");
    }

    let human = run(&["check", "tests/specs/Jugs.tla", "--cpu"]);
    assert_eq!(human.status.code(), Some(12));
    assert!(
        stdout(&human).contains("Error: Invariant NotSolved is violated."),
        "{}",
        stdout(&human)
    );
}

#[test]
fn one_levels_failures_weigh_alike_in_every_search() {
    // the level after x = 1 holds a kept x = 3, a pruned x = 4 and the deadlock at x = 2.
    // With no deadlock check TLC stops on Inv at the pruned x = 4 (LevelFailures.cfg), and on
    // Early at the kept x = 3 before Late at x = 4 (LevelFailuresOrder.cfg). With deadlock
    // checking on, TLC still stops on Inv at x = 4 first (LevelFailuresDead.cfg), because its
    // queue expands x = 1 before x = 2, and every search mode must agree with TLC
    let dir = target().join("spill-level-failures");
    std::fs::create_dir_all(&dir).expect("spill dir");
    let spill = dir.to_str().expect("utf-8");
    for (cfg, name, trace) in [
        ("LevelFailures.cfg", "Inv", &["0", "1", "4"][..]),
        ("LevelFailuresOrder.cfg", "Early", &["0", "1", "3"][..]),
        ("LevelFailuresDead.cfg", "Inv", &["0", "1", "4"][..]),
    ] {
        let cfg = format!("tests/specs/{cfg}");
        for mode in [
            &[][..],
            &["--compact", "1024"][..],
            &["--compact", "1024", "--spill", spill][..],
        ] {
            let args = [
                &[
                    "check",
                    "tests/specs/LevelFailures.tla",
                    &cfg,
                    "--cpu",
                    "--json",
                ][..],
                mode,
            ]
            .concat();
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{args:?}: {v}");
            assert_eq!(v["violation"]["property"], name, "{args:?}: {v}");
            let xs: Vec<&str> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["tla"]["x"].as_str().expect("x"))
                .collect();
            assert_eq!(xs, trace, "{args:?}: {v}");
        }
    }
}

#[test]
fn a_full_table_or_another_worker_keeps_the_levels_invariant() {
    let xs = |v: &Value| -> Vec<String> {
        (v["trace"].as_array().expect("a trace").iter())
            .map(|s| s["tla"]["x"].as_str().expect("x").to_string())
            .collect()
    };
    // a level's failed invariant wins over the slots the level passes, at Init (a kept or a
    // pruned state) and after it, and its deadlock over an invariant another worker found failed,
    // in every search, as TLC weighs them: on WorkerFailures it stops on the deadlock at x = 0,
    // the first state it expands
    let dir = target().join("spill-full-table");
    std::fs::create_dir_all(&dir).expect("spill dir");
    let spill = dir.to_str().expect("utf-8");
    let modes = [
        &[][..],
        &["--compact", "4096"][..],
        &["--compact", "4096", "--spill", spill][..],
    ];
    for (spec, cfg, name, trace, slots) in [
        ("FullInit", "FullInitKept", "Kept", &["0"][..], "2"),
        ("FullInit", "FullInitPruned", "Pruned", &["3"][..], "2"),
        ("FullInit", "FullInitPruned", "Pruned", &["3"][..], "4"),
        ("FullSpan", "FullSpan", "Inv", &["0", "1"][..], "2"),
        ("LaterSpan", "LaterSpan", "Inv", &["1", "5"][..], "2"),
        ("LaterSpan", "LaterSpan", "Inv", &["1", "5"][..], "4"),
        ("LaterSpan", "LaterSpan", "Inv", &["1", "5"][..], "8"),
    ] {
        let (spec, cfg) = (
            format!("tests/specs/{spec}.tla"),
            format!("tests/specs/{cfg}.cfg"),
        );
        for backend in ["auto", "jit"] {
            for (mode, threads) in modes.iter().flat_map(|m| [(m, "1"), (m, "4")]) {
                let sized = ["--slots", slots, "--threads", threads];
                let args = [
                    &[
                        "check",
                        &spec,
                        &cfg,
                        "--cpu",
                        "--cpu-backend",
                        backend,
                        "--json",
                    ][..],
                    &sized,
                    mode,
                ]
                .concat();
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(12), "{args:?}: {v}");
                assert_eq!(v["violation"]["property"], name, "{args:?}: {v}");
                assert_eq!(xs(&v), trace, "{args:?}: {v}");
            }
        }
    }
    // the compiled searches hold no interval of WorkerFailures' 20,001 members, so they check
    // the same model over 4,000
    let small = tempfile::tempdir().expect("a temporary directory");
    let source = std::fs::read_to_string(repo().join("tests/specs/WorkerFailures.tla"))
        .expect("read the spec")
        .replace("20001", "4000")
        .replace("20000", "3999");
    let small = small.path().join("WorkerFailures.tla");
    std::fs::write(&small, source).expect("write the spec");
    std::fs::copy(
        repo().join("tests/specs/WorkerFailures.cfg"),
        small.with_extension("cfg"),
    )
    .expect("copy the cfg");
    let small = small.to_str().expect("utf-8");
    let wide = "tests/specs/WorkerFailures.tla";
    for (spec, mode) in [(wide, modes[0])]
        .into_iter()
        .chain(modes.map(|mode| (small, mode)))
    {
        let args = [
            &["check", spec, "--cpu", "--json", "--threads", "8"][..],
            mode,
        ]
        .concat();
        // the workers race for chunks, so a few runs give the deadlock a chance to land first
        for _ in 0..4 {
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(11), "{args:?}: {v}");
            assert_eq!(v["result"], "deadlock", "{args:?}: {v}");
            assert_eq!(xs(&v), ["0"], "{args:?}: {v}");
        }
    }

    // past an overflow the spill search checks, in a fresh table, successors the others' full
    // table never took, and fails another invariant there (Preferred at x = 7), but the level's
    // first failure in TLC's order names the verdict in every search (TLC: EarlierSeen)
    let (spec, cfg) = ("tests/specs/LaterKept.tla", "tests/specs/LaterKept.cfg");
    let small = ["--slots", "4", "--threads", "1"];
    for mode in modes {
        let (name, trace) = ("EarlierSeen", ["0", "2"]);
        let args = [&["check", spec, cfg, "--cpu", "--json"][..], &small, mode].concat();
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{args:?}: {v}");
        assert_eq!(v["violation"]["property"], name, "{args:?}: {v}");
        assert_eq!(xs(&v), trace, "{args:?}: {v}");
    }
}

#[test]
fn deadlock_exits_11() {
    let out = run(&["check", "tests/specs/Countdown.tla", "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(11));
    assert_eq!(json(&out)["result"], "deadlock");

    let human = run(&["check", "tests/specs/Countdown.tla", "--cpu"]);
    assert_eq!(human.status.code(), Some(11));
    assert!(stdout(&human).contains("Error: Deadlock reached."));
}

/// A runtime tree missing some of its files, as a CI cache's cleanup of `target/` can leave
/// it, is refused rather than built from, and one removed whole is written again safely even
/// when concurrent checks race on the same pruned cache
#[test]
fn a_pruned_runtime_tree_is_rewritten() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let check = |spec: &str, backend: &str| {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.env("WARPSPEC_TIER0", "off");
        cmd.args(["check", spec, "--cpu", "--cpu-backend", backend, "--json"])
            .arg("--cache-dir")
            .arg(cache.path())
            .current_dir(repo());
        json(&cmd.output().expect("run warpspec"))
    };

    // only a rustc build reads the tree, so a JIT check never writes it
    let targets = cache.path().join("v1/targets");
    let jit = check("tests/specs/Jugs.tla", "jit");
    assert_eq!(jit["result"], "violation", "{jit}");
    assert!(!targets.exists());

    // another spec builds the tree, so the racing Jugs checks below each build a runner
    let first = check("tests/specs/Countdown.tla", "rustc");
    assert_eq!(first["result"], "deadlock", "{first}");
    // the tree sits beside the target directory of the toolchain that builds it
    let trees: Vec<PathBuf> = std::fs::read_dir(&targets)
        .expect("a targets directory")
        .map(|e| e.expect("an entry").path().join("runtime"))
        .flat_map(|runtime| std::fs::read_dir(runtime).expect("a runtime directory"))
        .map(|e| e.expect("an entry").path())
        .collect();
    assert_eq!(trees.len(), 1, "{trees:?}");
    let tree = &trees[0];
    std::fs::remove_dir_all(tree.join("host")).expect("the host sources");
    let partial = check("tests/specs/Jugs.tla", "rustc");
    assert_eq!(partial["result"], "stopped", "{partial}");
    assert_eq!(partial["exit_code"], 1, "{partial}");
    assert!(
        partial["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("holds other files than this warpspec embeds")),
        "{partial}"
    );
    std::fs::remove_dir_all(tree).expect("the whole tree");

    // four concurrent rustc checks race to write the tree again: each invokes cargo against
    // runtime/<hash>/host, so a second process moving the first's tree aside would fail cargo
    let barrier = std::sync::Arc::new(std::sync::Barrier::new(4));
    let handles: Vec<_> = (0..4)
        .map(|_| {
            let barrier = barrier.clone();
            let cache_dir = cache.path().to_path_buf();
            std::thread::spawn(move || {
                let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
                cmd.env("WARPSPEC_TIER0", "off");
                cmd.args([
                    "check",
                    "tests/specs/Jugs.tla",
                    "--cpu",
                    "--cpu-backend",
                    "rustc",
                    "--json",
                ])
                .arg("--cache-dir")
                .arg(&cache_dir)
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
    assert!(tree.join("host/Cargo.toml").is_file());
}

/// Bag keys holding a token whose q each pass adds a count to, with no TypeOK, settle at the
/// integer room rather than widen every generation round until the round limit, and the model
/// matches TLC's counts; a room of 3 keeps the model small
#[test]
fn bag_keys_built_by_arithmetic_settle_and_match_tlc() {
    let out = run(&[
        "check",
        "specs/regress/MapBagArith.tla",
        "specs/regress/MapBagArith.cfg",
        "--cpu",
        "--json",
        "--int-bits",
        "2",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(counts(&v), (36, 85, 9));
}

/// A set that creeps past its integer room is still held there when an unrelated variable
/// holds the values it creeps through, a finite set that creeps once widens, so a violation
/// past a widened invariant bound is reported rather than an overflow, and a copy of another
/// variable's members widens past the room however it is reached
#[test]
fn room_holds_only_what_creeps_on_and_matches_tlc() {
    // TLC's distinct states, states generated and depth, or the invariant it reports violated
    // with the trace's length
    for (spec, cfg, bits, want) in [
        ("SetUnrelated", "SetUnrelated", "1", Ok((2, 4, 1))),
        ("MapBagUnrelated", "MapBagUnrelated", "2", Ok((36, 85, 9))),
        ("WideHeld", "WideHeld", "2", Err(("TypeOK", 2))),
        ("CopyEnumSet", "CopyEnumSet", "2", Ok((5, 6, 5))),
        ("CopyEnumSet", "CopyEnumViolation", "2", Err(("Inv", 3))),
        ("CopySelect", "CopySelect", "2", Ok((24, 32, 5))),
    ] {
        let tla = format!("specs/regress/{spec}.tla");
        let cfg = format!("specs/regress/{cfg}.cfg");
        let out = run(&[
            "check",
            &tla,
            &cfg,
            "--cpu",
            "--threads",
            "1",
            "--json",
            "--int-bits",
            bits,
        ]);
        let v = json(&out);
        match want {
            Ok(want) => {
                assert_eq!(out.status.code(), Some(0), "{cfg}: {v}");
                assert_eq!(counts(&v), want, "{cfg}: {v}");
            }
            Err((name, len)) => {
                assert_eq!(out.status.code(), Some(12), "{cfg}: {v}");
                assert_eq!(v["violation"]["property"], name, "{cfg}: {v}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(len), "{cfg}: {v}");
            }
        }
    }
}

#[test]
fn sparse_set_past_its_capacity_stops_and_its_bound_matches_tlc() {
    let check = |cfg: &str, backend: &str, extra: &[&str]| {
        let cfg = format!("tests/specs/{cfg}.cfg");
        let args = ["check", "tests/specs/SparseOverflow.tla", &cfg, "--cpu"];
        let backend = ["--json", "--cpu-backend", backend];
        let out = run(&[&args[..], &backend, extra].concat());
        let v = json(&out);
        (out, v)
    };
    // TLC 2026.11.28, one worker: 131072 generated, 131072 distinct, depth 18
    let tlc = (131_072, 131_072, 18);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        // TLC accepts this spec; with no Cardinality bound the set starts at 16 members, so with
        // no widening the 17th must stop the run rather than vanish from the state
        let (out, v) = check("SparseOverflow", backend, &["--no-auto-widen"]);
        assert_stopped(backend, &out, &v, ("encoding_overflow", "a value left the"));

        // and the check that widens finishes with TLC's exact counts
        let (out, v) = check("SparseOverflow", backend, &[]);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(counts(&v), tlc, "{backend}: {v}");
        let steps = v["auto_widen"]["steps"].as_array();
        assert!(steps.is_some_and(|s| !s.is_empty()), "{backend}: {v}");

        // the proven Cardinality bound keeps its room past a smaller selected capacity
        for extra in [&[][..], &["--no-auto-widen", "--set-cap", "16"]] {
            let (out, v) = check("SparseOverflowBounded", backend, extra);
            assert_eq!(out.status.code(), Some(0), "{backend} {extra:?}: {v}");
            assert_eq!(v["result"], "ok", "{backend} {extra:?}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{extra:?}: {v}");
            assert_eq!(counts(&v), tlc, "{backend} {extra:?}: {v}");
        }
    }
    // with no widening the default check goes on to the interpreter, which has no such layout
    let (out, v) = check("SparseOverflow", "auto", &["--no-auto-widen"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), tlc, "{v}");
}

/// A set member's unbounded integer field, `sv : Nat` in SparseNatFieldOverflow's TypeOK, never
/// wraps: TLC counts sv to 40, past the 31 that 5 bits hold, and every compiled search reaches
/// TLC's counts whatever room `--int-bits` asks for, with and without `--no-auto-widen`
#[test]
fn a_set_members_unbounded_field_never_wraps() {
    let (spec, cfg, result, want) = regress_verdict("SparseNatFieldOverflow");
    assert_eq!(result, "success");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for extra in [
            &[][..],
            &["--no-auto-widen"],
            &["--int-bits", "5", "--no-auto-widen"],
            &["--int-bits", "6", "--no-auto-widen"],
        ] {
            let args = ["check", &spec, &cfg, "--cpu", "--json"];
            let out = run(&[&args[..], &["--cpu-backend", backend], extra].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {extra:?}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{extra:?}: {v}");
            assert_eq!(Some(counts(&v)), want, "{backend} {extra:?}: {v}");
        }
    }
    // a cold default check agrees with TLC too
    let args = ["check", &spec, &cfg, "--cpu", "--json"];
    let out = run(&[&args[..], &["--cpu-backend", AUTO_COLD]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "auto: {v}");
    assert_eq!(Some(counts(&v)), want, "auto: {v}");
}

/// A union stored into a sparse set of a narrower member type rekeys its operands into the
/// set's type, and fails TypeOK as TLC finds it: past the set's slots, or with a record the
/// type cannot hold. A union the variable's type does not list matches TLC's counts
/// (specs/regress/SparseStoreWide.tla)
#[test]
fn sparse_store_of_a_wider_union_matches_tlc() {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (spec, cfg, result, want) = regress_verdict("SparseStoreWide");
        let check = |spec: &str, cfg: &str| {
            let out = run(&[
                "check",
                spec,
                cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            (out, v)
        };
        let (out, v) = check(&spec, &cfg);
        assert_tlc_verdict(backend, &out, &v, &result, want);
        for cfg in ["SparseStoreOverflow", "SparseStoreOutside"] {
            let (out, v) = check(
                "tests/specs/SparseStoreOverflow.tla",
                &format!("tests/specs/{cfg}.cfg"),
            );
            // TLC 2026.11.28: 2 distinct, 2 generated, depth 2
            assert_eq!(out.status.code(), Some(12), "{cfg} {backend}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{cfg}: {v}");
            assert_eq!(v["violation"]["property"], "TypeOK", "{cfg} {backend}: {v}");
            assert_eq!(counts(&v), (2, 2, 2), "{cfg} {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(2),
                "{cfg} {backend}: {v}"
            );
        }
    }
}

/// Sparse sets of records take the sets an action builds for them as TLC's sets do and stay
/// sparse, rather than falling back to the interned arena: each fixture's counts are TLC's
/// (specs/regress/manifest.json) on each CPU backend and storage mode
#[test]
fn sparse_fixtures_stay_sparse_and_match_tlc() {
    // `IF c THEN {[...]} ELSE {}` over records too many to list, in \cup, \, UNION and IF
    const MODULES: &[&str] = &["SparseGuardedCup", "SparseNatField", "SparseStoreWide"];
    for name in MODULES {
        let (spec, cfg, result, want) = regress_verdict(name);
        for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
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
            let tag = format!("{name} {backend}");
            assert!(
                !v["notes"].to_string().contains("held as handles"),
                "{tag}: {v}"
            );
            assert_tlc_verdict(&tag, &out, &v, &result, want);
        }
        // compact and spill storage modes on JIT agree too
        let spill = tempfile::tempdir().expect("spill dir");
        for (mode, extra) in [
            ("compact", vec!["--compact", "4096"]),
            (
                "spill",
                vec![
                    "--compact",
                    "4096",
                    "--spill",
                    spill.path().to_str().expect("utf-8"),
                    "--spill-ram",
                    "16M",
                ],
            ),
        ] {
            let mut args = vec![
                "check",
                &spec,
                &cfg,
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ];
            args.extend_from_slice(&extra);
            let out = run(&args);
            let v = json(&out);
            assert_tlc_verdict(&format!("{name} {mode}"), &out, &v, &result, want);
        }
    }
}

/// A CONSTRAINT bound on a sparse set's size leaves room for one member more; a successor
/// past even that is checked against the invariants on the values its action built, all its
/// members kept, and then pruned, as TLC does. The JIT checks those pruned states as the rustc
/// runner does
#[test]
fn sparse_set_past_its_constraint_room_is_checked_then_pruned() {
    let check = |cfg: &str, backend: &str| {
        let out = run(&[
            "check",
            "tests/specs/SparseConstraintJump.tla",
            cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        (out.status.code(), v)
    };
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        // TLC: no error, 2 states generated, 1 distinct
        let (code, v) = check("tests/specs/SparseConstraintJump.cfg", backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{backend}: {v}");
        // TLC: Small is violated by the pruned {1, 2, 3}, all three members counted
        let (code, v) = check("tests/specs/SparseConstraintJumpSmall.cfg", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Small", "{backend}: {v}");
    }
}

/// A counterexample through sparse sets of records with set fields prints the same states
/// whichever backend decodes them
#[test]
fn sparse_trace_decodes_alike_on_every_cpu_backend() {
    let traces: Vec<Value> = harness::active_backends(&["interp", "jit", "rustc", "auto"])
        .into_iter()
        .map(|backend| {
            let out = run(&[
                "check",
                "specs/regress/SparseNested.tla",
                "specs/regress/SparseNestedTrace.cfg",
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["result"], "violation", "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Short");
            assert_eq!(counts(&v), (5, 5, 2));
            if backend != "auto" {
                assert_eq!(v["cpu_backend"], backend, "{v}");
            }
            v["trace"].clone()
        })
        .collect();
    let states = traces[0].as_array().expect("a trace");
    assert_eq!(states.len(), 2, "{}", traces[0]);
    assert_eq!(
        states[0]["tla"]["pieces"],
        "{{<<2, 2>>}, {<<0, 0>>, <<0, 1>>}}"
    );
    assert_eq!(states[1]["action"], "Take");
    assert_eq!(states[1]["tla"]["pieces"], "{{<<0, 0>>, <<0, 1>>}}");
    assert_eq!(
        states[1]["vars"]["msgs"],
        serde_json::json!([
            {"type":"a","bal":1},
            {"type":"b","bal":1,"val":[2],"acc":7},
            {"type":"b","bal":2,"val":[1,3],"acc":101}
        ])
    );
    for trace in &traces[1..] {
        assert_eq!(trace, &traces[0]);
    }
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
    // where TLC says it, without the label and full stop of TLC's line
    assert_eq!(
        v["error"]["message"],
        "Assumption line 8, col 8 to line 8, col 58 of module ParamAssume is false"
    );
}

/// Modules after the root in its file, nested instance paths, a nested module instantiated
/// with its variables as parameters or under an explicit WITH, operator constants substituted
/// by a LAMBDA and passed on, a spec with only ASSUMEs, SubSeq of a function on 1..n, and a
/// subset of a filter over Nat, each against TLC's counts and exit codes
#[test]
fn nested_modules_instances_and_assumption_only_specs_match_tlc() {
    for (spec, cfg, want) in [
        ("NestFwd", "NestFwd", (13, 30, 5)),
        ("NestParam", "NestParam", (35, 59, 8)),
        ("AssumeOnly", "AssumeOnly", (0, 0, 0)),
        ("SubSeqFun", "SubSeqFun", (64, 96, 2)),
        ("SubSeqConst", "SubSeqConst", (7, 11, 2)),
        ("ParamPassOp", "ParamPassOp", (3, 3, 3)),
        ("ParamVarWith", "ParamVarWith", (4, 4, 4)),
        ("SubsetLazy", "SubsetLazy", (2, 4, 1)),
        ("SubsetNested", "SubsetNested", (2, 4, 1)),
        ("AssumeLazy", "AssumeLazy", (0, 0, 0)),
    ] {
        let out = run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            &format!("specs/regress/{cfg}.cfg"),
            "--cpu",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(0), "{spec}: {}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["result"], "ok", "{spec}");
        assert_eq!(counts(&v), want, "{spec}");
    }
    let out = run(&[
        "check",
        "specs/regress/AssumeOnly.tla",
        "specs/regress/AssumeOnlyFalse.cfg",
        "--cpu",
    ]);
    assert_eq!(out.status.code(), Some(10));
    assert!(
        stdout(&out).contains(
            "Error: Assumption line 7, col 8 to line 7, col 46 of module AssumeOnly is false."
        ),
        "{}",
        stdout(&out)
    );
    // TLC evaluates the set a filter ranges over though the subset tested is empty, builds a
    // filter over a set it can list, and stops on an ASSUME it fails to evaluate in a spec
    // with behaviors too, so none of these passes
    for spec in [
        "AssumeBase",
        "AssumeFilter",
        "AssumeNext",
        "AssumeAssert",
        "AssumeNonBool",
    ] {
        let out = run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            "--json",
            &format!("specs/regress/{spec}.cfg"),
            "--cpu",
        ]);
        assert_eq!(out.status.code(), Some(10), "{spec}: {}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "assumption", "{spec}: {v}");
        assert!(v["stats"].is_null(), "{v}");
    }
    // TLC computes Bitwise's shiftR in Java through a named instance, also of a module that
    // instantiates Bitwise without a name, and shifts a negative argument unlike its definition
    for (spec, at) in [
        ("QualWrapper", "line 12, col 8 to line 12, col 27"),
        ("QualNative", "line 8, col 8 to line 8, col 27"),
    ] {
        let out = run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            &format!("specs/regress/{spec}.cfg"),
            "--cpu",
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{spec}: {text}");
        assert!(
            text.contains(&format!(
                "Error: Assumption {at} of module {spec} is false."
            )),
            "{spec}: {text}"
        );
    }
    // the set a filter over Nat ranges over is evaluated though no element is tested
    let out = run(&[
        "check",
        "specs/regress/SubsetBaseCheck.tla",
        "specs/regress/SubsetBaseCheck.cfg",
        "--cpu",
    ]);
    // TLC names neither the invariant nor the state of an error it raised on an initial state
    assert_eq!(out.status.code(), Some(75), "{}", stdout(&out));
    assert_eq!(
        below_heading(
            &stdout(&out),
            "SubsetBaseCheck.tla with SubsetBaseCheck.cfg"
        ),
        "The second argument of \\div is 0.\n\
         1 states generated, 1 distinct states found, 1 states left on queue.\n"
    );
}

#[allow(non_snake_case)]
mod StatelessSpec {
    use super::*;

    const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
        all: &["auto", AUTO_COLD, "jit", "rustc", "interp"],
        fast: &["auto", AUTO_COLD, "jit", "interp"],
    };
    type Totals = (u64, u64, u64);
    type Expected = (i32, &'static str, Option<&'static str>, Option<Totals>);
    const ZERO: Option<Totals> = Some((0, 0, 0));

    fn check(spec: &str, cfg: &str, backend: &str, expected: Expected) -> Value {
        check_mode(spec, cfg, backend, &[], expected)
    }

    fn check_mode(
        spec: &str,
        cfg: &str,
        backend: &str,
        mode: &[&str],
        expected: Expected,
    ) -> Value {
        let args = ["check", spec, cfg, "--cpu-backend", backend, "--json"];
        let out = run(&[&args[..], mode].concat());
        let v = json(&out);
        let at = format!("{spec} {cfg} {backend}: {v}");
        let (code, result, error, totals) = expected;
        assert_eq!(out.status.code(), Some(code), "{at}");
        assert_eq!(v["exit_code"], code, "{at}");
        assert_eq!(v["result"], result, "{at}");
        assert_eq!(v["error"]["kind"].as_str(), error, "{at}");
        if let Some(totals) = totals {
            assert_eq!(counts(&v), totals, "{at}");
            assert_eq!(closing(&v)["queue"], 0, "{at}");
        } else {
            assert!(v["stats"].is_null() && v["stopped_bfs"].is_null(), "{at}");
        }
        if matches!(code, 11..=13) {
            assert_eq!(
                v["trace"],
                serde_json::json!([{"action":"Initial predicate","state":1,"vars":{},"tla":{}}]),
                "{at}"
            );
        } else {
            assert!(v["trace"].is_null(), "{at}");
        }
        for field in ["runner", "compiled_bfs", "lasso_trace", "simulation"] {
            assert!(v[field].is_null(), "{field}: {at}");
        }
        v
    }

    #[test]
    fn regression_fixtures() {
        let passed = (0, "ok", None, ZERO);
        let config = (151, "stopped", Some("config"), None);
        let evaluation = (75, "error", Some("init_evaluation"), ZERO);
        for (module, cfg, expected) in [
            ("StatelessSpec", "StatelessSpec", passed),
            ("StatelessSpecDiv", "StatelessSpecDiv", evaluation),
            ("StatelessSpecError", "StatelessSpecError", evaluation),
            ("StatelessSpecError", "StatelessSpecErrorProp", evaluation),
            ("StatelessSpecValue", "StatelessSpecTrueProp", passed),
            ("StatelessSpecValue", "StatelessSpecFalseProp", config),
            ("StatelessSpecValue", "StatelessSpecNumProp", config),
            ("StatelessInit", "StatelessInit", passed),
            ("StatelessProperty", "StatelessPropertyBox", config),
            ("StatelessProperty", "StatelessPropertyConst", config),
        ] {
            let spec = format!("specs/regress/{module}.tla");
            let cfg_path = format!("specs/regress/{cfg}.cfg");
            for backend in BACKENDS {
                let v = check(&spec, &cfg_path, backend, expected);
                assert!(v["violation"].is_null(), "{cfg} {backend}: {v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{cfg} {backend}: {v}");
            }
        }
    }

    #[test]
    fn startup_and_empty_state() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("StatelessEdges.tla");
        let conf = spec.with_extension("cfg");
        let body = r#"---- MODULE StatelessEdges ----
EXTENDS Integers, TLC
StartupPrint == PrintT("startup")
Spec == [][TRUE]_<<>>
T == TRUE
F == FALSE
Num == 7
Fault == 1 \div 0
RuntimeInit == TLCGet("level") = 0
RuntimeStep == (TLCGet("level") >= 0)'
"#;
        let passed = (0, "ok", None, ZERO);
        let config = (151, "stopped", Some("config"), None);
        let evaluation = (75, "error", Some("init_evaluation"), ZERO);
        let no_action = (75, "error", Some("no_next_action"), None);
        let assumption = (10, "error", Some("assumption"), None);
        let yes = r#"Print("assume", TRUE)"#;
        let no = r#"Print("assume", FALSE)"#;
        let fault = r#"Print("assume", TRUE) /\ (1 \div 0 = 0)"#;
        let printed_yes = Some(r#""assume"  TRUE"#);
        let printed_no = Some(r#""assume"  FALSE"#);
        for (cfg, assume, expected, printed) in [
            ("SPECIFICATION Spec", yes, passed, printed_yes),
            ("SPECIFICATION Spec", no, assumption, printed_no),
            ("SPECIFICATION Spec", fault, assumption, printed_yes),
            ("SPECIFICATION Spec\nINVARIANT T", yes, passed, printed_yes),
            ("SPECIFICATION Spec\nINVARIANT F", yes, config, None),
            ("SPECIFICATION T", yes, config, None),
            ("SPECIFICATION F", yes, config, None),
            ("SPECIFICATION Num", yes, evaluation, printed_yes),
            ("INIT T", yes, config, None),
            ("INIT Fault", yes, evaluation, printed_yes),
            ("INIT RuntimeInit", yes, no_action, printed_yes),
            ("NEXT T", yes, config, None),
            ("NEXT RuntimeStep", yes, passed, printed_yes),
            (
                "INIT RuntimeInit\nNEXT RuntimeStep",
                yes,
                (0, "ok", None, Some((1, 2, 1))),
                printed_yes,
            ),
        ] {
            std::fs::write(&spec, format!("{body}ASSUME {assume}\n====\n")).unwrap();
            std::fs::write(&conf, format!("{cfg}\n")).unwrap();
            for backend in BACKENDS {
                let v = check(
                    spec.to_str().unwrap(),
                    conf.to_str().unwrap(),
                    backend,
                    expected,
                );
                let prints: Vec<_> = std::iter::once(r#""startup""#).chain(printed).collect();
                assert!(v["violation"].is_null(), "{cfg} {backend}: {v}");
                assert_eq!(
                    v["prints"],
                    serde_json::json!(prints),
                    "{cfg} {backend}: {v}"
                );
            }
        }
    }

    const POST: &str = r#"---- MODULE StatelessPost ----
EXTENDS Integers, TLC
RuntimeInit == TLCGet("level") = 0
EmptyInit == TLCGet("level") < 0
RuntimeStep == (TLCGet("level") >= 0)'
FalseNext == (TLCGet("level") < 0)'
Inv == TLCGet("level") < 0
Bad == TLCGet("distinct") = 0 /\ Print("post", FALSE)
P == TLCGet("level") >= 0
T == TRUE
Spec == [][TRUE]_<<>>
Good == TLCGet("distinct") = 0 /\ PrintT("post")
ASSUME PrintT("assume")
====
"#;

    #[test]
    fn postconditions_follow_tlcs_action_boundary() {
        let passed = (0, "ok", None, ZERO);
        let failed = (10, "violation", None, ZERO);
        let good = ("Good", "true", r#""post""#);
        let bad = ("Bad", "false", r#""post"  FALSE"#);
        for (selection, expected, (condition, outcome, printed)) in [
            ("SPECIFICATION Spec", passed, good),
            ("SPECIFICATION Spec", failed, bad),
            ("SPECIFICATION Spec\nPROPERTY T", failed, bad),
            ("SPECIFICATION Spec\nINVARIANT T", passed, good),
            ("NEXT RuntimeStep", failed, bad),
            ("NEXT RuntimeStep\nINVARIANT T", failed, bad),
        ] {
            let cfg = format!("{selection}\nPOSTCONDITION {condition}\n");
            check_post(&cfg, &[], expected, |v| {
                let post = &v["postcondition"];
                assert_eq!(post["checked"][0]["name"], condition, "{cfg}: {v}");
                assert_eq!(post["checked"][0]["outcome"], outcome, "{cfg}: {v}");
                assert_eq!(post["printed"], serde_json::json!([printed]));
                assert_eq!(v["prints"], serde_json::json!([r#""assume""#, printed]));
                if outcome == "false" {
                    assert_eq!(v["violation"]["kind"], "postcondition");
                    assert_eq!(v["violation"]["property"], condition);
                } else {
                    assert!(v["violation"].is_null());
                }
            });
        }
        for cfg in [
            "INIT EmptyInit\nPOSTCONDITION Bad",
            "INIT EmptyInit\n_POSSIBLE P",
        ] {
            check_post(cfg, &[], passed, |v| {
                assert!(v["postcondition"].is_null() && v["violation"].is_null());
                assert_eq!(v["prints"], serde_json::json!([r#""assume""#]));
            });
        }
        for selection in [
            "NEXT RuntimeStep",
            "SPECIFICATION Spec\nINVARIANT T",
            "SPECIFICATION Spec\nPROPERTY T",
        ] {
            check_post(&format!("{selection}\n_POSSIBLE P"), &[], failed, |v| {
                assert_eq!(
                    v["violation"],
                    serde_json::json!({"kind":"possible","property":"P"})
                );
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "false");
                assert_eq!(v["prints"], serde_json::json!([r#""assume""#, "<<>>"]));
            });
        }
        for cfg in [
            "SPECIFICATION Spec\nINVARIANT Inv\nPOSTCONDITION Bad",
            "SPECIFICATION Spec\nPROPERTY P\n_POSSIBLE P",
        ] {
            check_post(cfg, &[], (151, "stopped", Some("config"), None), |v| {
                assert_eq!(v["prints"], serde_json::json!([]), "{v}");
                assert!(v["postcondition"].is_null(), "{v}");
            });
        }
    }

    fn check_post(cfg: &str, mode: &[&str], expected: Expected, verify: impl Fn(&Value)) {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("StatelessPost.tla");
        let conf = spec.with_extension("cfg");
        std::fs::write(&spec, POST).unwrap();
        std::fs::write(&conf, cfg).unwrap();
        for backend in BACKENDS {
            let v = check_mode(
                spec.to_str().unwrap(),
                conf.to_str().unwrap(),
                backend,
                mode,
                expected,
            );
            verify(&v);
        }
    }

    #[test]
    fn dfid_distinguishes_no_actions_from_a_deadlock() {
        let one = (0, "ok", None, Some((1, 1, 1)));
        let empty = (0, "ok", None, ZERO);
        let deadlock = (11, "deadlock", None, Some((1, 1, 1)));
        let mode = &["--dfid", "2"];
        for (cfg, expected) in [
            ("INIT RuntimeInit", one),
            ("INIT RuntimeInit\nPOSTCONDITION Bad", one),
            ("INIT EmptyInit\nPOSTCONDITION Bad", empty),
            ("INIT EmptyInit\n_POSSIBLE P", empty),
            ("NEXT RuntimeStep\nPOSTCONDITION Bad", empty),
            ("NEXT RuntimeStep\n_POSSIBLE P", empty),
            ("INIT RuntimeInit\nNEXT FalseNext", deadlock),
        ] {
            check_post(cfg, mode, expected, |v| {
                assert_eq!(v["stats"]["dfid"]["max_depth"], 2, "{cfg}: {v}");
                assert_eq!(v["prints"], serde_json::json!([r#""assume""#]));
                assert!(v["postcondition"].is_null());
            });
        }
        // TLC's register access throws on the first state, not on an empty search
        let refused = (1, "stopped", Some("runner"), None);
        check_post("INIT RuntimeInit\n_POSSIBLE P", mode, refused, |v| {
            assert_eq!(v["error"]["reason"], "unsupported");
            assert!(v["postcondition"].is_null() && v["violation"].is_null());
        });
    }

    #[test]
    fn initial_failures_precede_the_empty_action_return() {
        let missing = (151, "stopped", Some("config"), None);
        let no_action = (75, "error", Some("no_next_action"), None);
        for (selection, expected) in [
            ("INIT RuntimeInit", no_action),
            ("INIT RuntimeInit\nINVARIANT Inv", missing),
            ("NEXT RuntimeStep\nINVARIANT Inv", missing),
        ] {
            let cfg = format!("{selection}\nPOSTCONDITION Bad");
            check_post(&cfg, &[], expected, |v| {
                assert!(v["postcondition"].is_null() && v["violation"].is_null());
            });
        }
        for (field, exit) in [
            ("PROPERTY Inv", 13),
            ("NEXT RuntimeStep\nINVARIANT Inv", 12),
        ] {
            let cfg = format!("INIT RuntimeInit\n{field}\nPOSTCONDITION Bad");
            check_post(&cfg, &[], (exit, "violation", None, None), |v| {
                assert_eq!(v["violation"]["property"], "Inv");
                assert_eq!(v["postcondition"]["checked"][0]["name"], "Bad");
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "false");
            });
        }
    }

    #[test]
    fn tlc_mode_observes_the_same_action_boundary() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("StatelessPost.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(&spec, POST).unwrap();
        std::fs::write(
            dir.path().join("P.tla"),
            r#"---- MODULE P ----
EXTENDS Integers, TLC
Post == Print("command", TLCGet("level") < 0)
====
"#,
        )
        .unwrap();
        for (selection, flags, exit, totals) in [
            (
                "INIT RuntimeInit",
                ["-dfid", "2"],
                0,
                "1 states generated, 1 distinct states found.",
            ),
            (
                "NEXT RuntimeStep",
                ["-postCondition", "P!Post"],
                10,
                "0 states generated, 0 distinct states found, 0 states left on queue.",
            ),
        ] {
            std::fs::write(&cfg, selection).unwrap();
            let out = run(&[
                "tlc",
                "-workers",
                "1",
                flags[0],
                flags[1],
                "-config",
                cfg.to_str().unwrap(),
                spec.to_str().unwrap(),
            ]);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(exit), "{text}");
            assert!(text.contains(totals), "{text}");
            assert_eq!(
                text.contains("Model checking completed. No error has been found."),
                exit == 0,
                "{text}"
            );
            assert_eq!(
                text.matches(r#""command"  FALSE"#).count(),
                usize::from(exit == 10),
                "{text}"
            );
        }
    }
}

#[test]
fn tlc_mode_dfid_uses_startup_actions_even_without_a_compiler_snapshot() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("OnlyInit.tla");
    std::fs::write(spec.with_extension("cfg"), "INIT Init").unwrap();
    for (body, prints) in [
        // a function over Nat cannot leave the interpreter in a startup snapshot
        (
            r"VARIABLE x
F == [i \in Nat |-> i]
ASSUME F[1] = 1
Init == x = 0",
            0,
        ),
        (
            r#"ASSUME PrintT(1)
Init == TLCGet("level") = 0"#,
            1,
        ),
    ] {
        std::fs::write(
            &spec,
            format!("---- MODULE OnlyInit ----\nEXTENDS Naturals, TLC\n{body}\n====\n"),
        )
        .unwrap();
        let out = warpspec(&["tlc", "-workers", "1", "-dfid", "2"])
            .cpu_backend_env("interp")
            .arg(&spec)
            .output()
            .unwrap();
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{body}: {text}");
        assert_eq!(
            text.lines().filter(|line| *line == "1").count(),
            prints,
            "{body}: {text}"
        );
        assert!(
            text.contains("Model checking completed. No error has been found."),
            "{body}: {text}"
        );
        assert!(
            text.contains("1 states generated, 1 distinct states found."),
            "{body}: {text}"
        );
    }
}

#[test]
fn tlc_mode_dfid_announces_completion_only_when_tlc_does() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Deepen.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Deepen ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Empty == x = 0 /\ x = 1
Inc == x' = x + 1
Limited == x < 1 /\ Inc
Loop == x' = x
Disabled == x < 0 /\ Inc
====",
    )
    .unwrap();
    // identical counts can mean no actions or an action with no successors
    let finite = "INIT Init NEXT Limited CHECK_DEADLOCK FALSE";
    let disabled = "INIT Init NEXT Disabled CHECK_DEADLOCK FALSE";
    for (cfg, bound, generated, distinct, exit, completed) in [
        ("INIT Init", "2", 1, 1, 0, true),
        ("INIT Init", "3", 1, 1, 0, true),
        ("INIT Init NEXT Inc", "2", 2, 2, 0, false),
        ("INIT Init NEXT Inc", "3", 4, 3, 0, false),
        ("INIT Init NEXT Loop", "2", 2, 1, 0, false),
        ("INIT Init NEXT Loop", "3", 2, 1, 0, true),
        ("INIT Init NEXT Limited", "2", 2, 2, 0, false),
        ("INIT Init NEXT Limited", "3", 3, 2, 11, false),
        (finite, "3", 3, 2, 0, false),
        (finite, "4", 3, 2, 0, true),
        (disabled, "2", 1, 1, 0, false),
        ("INIT Empty NEXT Inc", "2", 0, 0, 0, false),
    ] {
        std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
        let out = warpspec(&["tlc", "-tool", "-workers", "1", "-dfid", bound])
            .cpu_backend_env("interp")
            .arg(&spec)
            .output()
            .unwrap();
        let text = stdout(&out);
        let at = format!("{cfg} -dfid {bound}: {text}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        let totals = format!("{generated} states generated, {distinct} distinct states found.");
        assert!(text.lines().any(|line| line == totals), "{at}");
        assert_eq!(
            text.matches("@!@!@STARTMSG 2193:0 @!@!@").count(),
            usize::from(completed),
            "{at}"
        );
    }
}

/// Generator gaps found against TLC, each now checked as TLC checks it: IF over a singleton
/// literal set, unions of runtime records, Init values of differing shapes, Init's evaluation
/// errors, `[j \in 1..n |-> e]` past a word, `<-` with a built-in constant, a PROPERTY or
/// INVARIANT that is a constant, EXCEPT and SelectSeq over empty or enum-typed functions,
/// `:>` and `@@` with runtime keys, set operations mixing model values with integers, Bags'
/// IsABag as TLC's Java computes it, on records and functions over runtime sets too, ENABLED
/// of an operator argument or a LET in an instance, sequences of tuples checked by index, a
/// SPECIFICATION over no variables, without Init or that is a constant, a function over a
/// domain Next has not widened yet applied to a runtime value, a cfg `<-` of a defined
/// INVARIANT or PROPERTY, an invariant that is no Boolean or fails on an initial state, even one
/// a CONSTRAINT prunes, and `\o` of sequences whose joined elements need a wider word. The
/// verdict and a pass's counts are TLC's, read from specs/regress/manifest.json, whose TLC
/// logs are under results/tlc/regress
#[test]
fn generator_parity_fixtures_match_tlc() {
    const MODULES: &[&str] = &[
        "IfRecordSingleton",
        "IfIntSingleton",
        "GrowFixpoint",
        "SetMapImages",
        "UnionOverflow",
        "ShapeTupLonger",
        "ShapeTupShorter",
        "ShapeTupBool",
        "ShapeTupEmpty",
        "ShapeRecFields",
        "ShapeTupAppend",
        "InitTailEmpty",
        "InitAssertFails",
        "HeadTailUnreached",
        "FuncLitWide",
        "FuncLitRuntimeN",
        "FuncLitRuntimeTyped",
        "SubstFalse",
        "SubstFalseUnused",
        "SubstBuiltin",
        "PropConst",
        "PropConstFalse",
        "InvConstFalse",
        "EmptyExcept",
        "EmptySelect",
        "SelectSeqTuple",
        "EmptyEnumOps",
        "EnumSelect",
        "FunMerge",
        "FunMergeOver",
        "SetMinusModel",
        "ConcatEnum",
        "BagsOverride",
        "EnabledInstanceArg",
        "EnabledInstanceTlc",
        "SeqTupleInv",
        "StatelessInit",
        "StatelessSpec",
        "SpecWithoutInit",
        "EmptyDomainApply",
        "EnabledLetScope",
        "CfgConstOverride",
        "CfgInvUndefined",
        "ConcatWidenWord",
        "SelectorFn",
        "SelectorLambda",
        "SelectorChain",
        "SelectorBadChain",
        "StatelessProperty",
        "BagNonFunction",
        "BagValue",
        "InvNotBoolean",
        "ConstPropError",
        "InitInvariantError",
        "CfgOverrideDefined",
        "StatelessSpecValue",
        "StatelessSpecError",
        "StatelessSpecDiv",
        "ConcatCutCap",
        "ConcatTwoPacked",
        "BagRuntime",
        "BagSparse",
        "BagVarRecord",
        "VarRecordDomain",
        "SparseNatField",
        "NatSubsetKey",
        "NatSubsetVariant",
        "InvRuntimeNotBoolean",
        "InitPrunedInvError",
        "SparseBitsetUnion",
        "SparseUnionNewBitset",
    ];
    let manifest: Value = serde_json::from_str(
        &std::fs::read_to_string(repo().join("specs/regress/manifest.json")).expect("manifest"),
    )
    .expect("manifest json");
    let mut models = Vec::new();
    for m in MODULES {
        let path = format!("specs/regress/{m}.tla");
        let entry = manifest["modules"]
            .as_array()
            .expect("modules")
            .iter()
            .find(|e| e["path"] == path.as_str())
            .unwrap_or_else(|| panic!("{path} is in the manifest"));
        for model in entry["models"].as_array().expect("models") {
            models.push((path.clone(), model.clone()));
        }
    }
    // bound concurrent subprocesses so wide hosts do not spike memory spawning all 70 at once
    let workers = std::thread::available_parallelism()
        .map_or(2, usize::from)
        .min(4)
        .min(models.len().max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let failures: Vec<String> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let models = &models;
            let next = &next;
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some((spec, model)) = models.get(i) else {
                        break;
                    };
                    let cfg = model["path"].as_str().expect("cfg");
                    let out = run(&["check", spec, cfg, "--cpu", "--json"]);
                    let v = json(&out);
                    let result = model["result"].as_str().expect("result");
                    let code = out.status.code();
                    let fine = match result {
                        "success" => {
                            let want = (
                                model["distinctStates"].as_u64().expect("distinct"),
                                model["totalStates"].as_u64().expect("total"),
                                model["stateDepth"].as_u64().expect("depth"),
                            );
                            code == Some(0) && counts(&v) == want
                        }
                        "evaluation error" => code == Some(75) && v["result"] == "error",
                        "config error" => code == Some(151),
                        "initial property failure" => code == Some(13),
                        r => {
                            let inv = r.strip_prefix("safety failure: ").expect("a verdict");
                            code == Some(12) && v["violation"]["property"] == inv
                        }
                    };
                    if !fine {
                        local.push(format!("{cfg}: TLC {result}, warpspec {code:?} {v}"));
                    }
                }
                local
            }));
        }
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("a check"))
            .collect()
    });
    assert!(failures.is_empty(), "{failures:#?}");
}

/// An invariant whose evaluation fails on an initial state is TLC's error computing the
/// initial states, exit 75, which the runner tells without a trace: under --no-trace, and
/// under a --trace-limit too small to hold the initial states
#[test]
fn an_initial_states_invariant_error_needs_no_trace() {
    for extra in [
        &[][..],
        &["--no-trace"],
        &["--trace-limit", "1"],
        &["--dfid", "5"],
    ] {
        let mut args = vec![
            "check",
            "specs/regress/InitInvariantError.tla",
            "specs/regress/InitInvariantError.cfg",
            "--cpu",
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{extra:?}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{extra:?}: {v}");
        assert_eq!(
            v["error"]["message"],
            "Attempted to access index 0 of tuple\n<<>>\nwhich is out of bounds.",
            "{extra:?}: {v}"
        );
    }
}

/// Subexpression selectors evaluate as TLC evaluates them: Selectors holds with TLC's counts,
/// and SelectorsViolated breaks `Q!(3)` on TLC's trace, x = 0, 2, 4
#[test]
fn subexpression_selectors_match_tlc() {
    let out = run(&[
        "check",
        "specs/regress/Selectors.tla",
        "specs/regress/Selectors.cfg",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(counts(&v), (5, 11, 3), "{v}");
    let out = run(&[
        "check",
        "specs/regress/SelectorsViolated.tla",
        "specs/regress/SelectorsViolated.cfg",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    let xs: Vec<&str> = v["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| s["tla"]["x"].as_str().expect("x"))
        .collect();
    assert_eq!(xs, ["0", "2", "4"], "{v}");
}

/// What TLC reported for one SPECIFICATION of [`spec_parts_inside_let_match_tlc`]
#[derive(Clone, Copy)]
enum SpecAnswer {
    /// No error, with distinct and generated states and the depth
    Holds(u64, u64, u64),
    /// `Inv` fails on the second state, which the action of this name reaches
    Fails(&'static str),
    /// An exit code and a part of the message
    Stops(i32, &'static str),
    /// A refusal, with a part of its reason: TLC crashes, or answers only because it catches
    /// its own exception
    Refused(&'static str),
}

/// TLC's `SpecProcessor.processConfigSpec` sees through a LET, a name and an operator applied
/// to arguments wherever one stands in a SPECIFICATION, and reads each part in the scope around
/// it: Init, Next, its subscript, fairness and constant conjuncts. Each answer is what TLC at
/// the pinned revision reported, with its prints in order
#[test]
fn spec_parts_inside_let_match_tlc() {
    use SpecAnswer::{Fails, Holds, Refused, Stops};

    struct Case {
        name: &'static str,
        /// The definitions after `Init`, `Next` and the ones every case shares
        defs: &'static str,
        /// The cfg lines after `SPECIFICATION Spec`
        cfg: &'static str,
        answer: SpecAnswer,
        prints: &'static [&'static str],
        /// Whether a compiled search answers it too, rather than leaving it to the interpreter
        compiled: bool,
    }
    let case = |name, defs, cfg, answer| Case {
        name,
        defs,
        cfg,
        answer,
        prints: &[],
        compiled: true,
    };
    let interpreted = |name, defs, cfg, answer| Case {
        compiled: false,
        ..case(name, defs, cfg, answer)
    };
    let printing = |name, defs, answer, prints| Case {
        prints,
        ..interpreted(name, defs, "", answer)
    };
    const FAIR: &str = "PROPERTY Flips\n";
    const INV: &str = "INVARIANT Inv\n";
    const TWO: SpecAnswer = Holds(2, 3, 2);
    const CAST: SpecAnswer = Refused("a parameter of an operator in the SPECIFICATION as its next");
    const CYCLE: SpecAnswer = Refused("a SPECIFICATION whose definitions name each other");
    const A: &str = "\"a\"";
    let cases = [
        // a LET around the whole formula
        case("Next", r"Spec == LET N == Next IN Init /\ [][N]_x", "", TWO),
        case("Init", r"Spec == LET I == Init IN I /\ [][Next]_x", "", TWO),
        case(
            "Both",
            r"Spec == LET I == Init N == Next IN I /\ [][N]_x",
            "",
            TWO,
        ),
        case(
            "Subscript",
            r"Spec == LET v == <<x>> w == v IN Init /\ [][Next]_w",
            "",
            TWO,
        ),
        case(
            "Whole",
            r"Spec == LET P == Init /\ [][Next]_x IN P",
            "",
            TWO,
        ),
        case(
            "Unused",
            r"Spec == LET Q == 1 \div 0 IN Init /\ [][Next]_x",
            "",
            TWO,
        ),
        // inside a conjunction, and nested
        case(
            "Conjunct",
            r"Spec == Init /\ (LET N == Next IN [][N]_x)",
            "",
            TWO,
        ),
        case(
            "Nested",
            r"Spec == LET N == Next IN LET M == N IN Init /\ [][M]_x",
            INV,
            Fails("Next"),
        ),
        // definitions with parameters, which name the action they split into
        case(
            "Param",
            r"Spec == LET Step(a) == x' = a IN Init /\ [][Step(1 - x)]_x",
            "",
            TWO,
        ),
        case(
            "Split",
            r"Spec == LET St(i) == x' = (x + i) % 3 IN Init /\ [][\E i \in {1, 2} : St(i)]_x",
            INV,
            Fails("St"),
        ),
        // a name the module defines only later is the LET's
        case(
            "DefinedLater",
            "Spec == LET Later == x = 0 IN Later /\\ [][Next]_x\nLater == x = 7",
            "",
            TWO,
        ),
        // a RECURSIVE declaration is no cycle by itself, and may name a definition after it
        interpreted(
            "RecursiveInit",
            r"Spec == (LET RECURSIVE P P == Init IN P) /\ [][Next]_x",
            "",
            TWO,
        ),
        case(
            "RecursiveWhole",
            r"Spec == LET RECURSIVE P P == Init /\ [][Next]_x IN P",
            "",
            TWO,
        ),
        case(
            "RecursiveAction",
            r"Spec == LET RECURSIVE N N == Next IN Init /\ [][N]_x",
            INV,
            Fails("Next"),
        ),
        case(
            "RecursiveForward",
            r"Spec == LET RECURSIVE P, Q, R P == Q Q == R R == Init /\ [][Next]_x IN P",
            "",
            TWO,
        ),
        case(
            "RecursiveCycle",
            r"Spec == LET RECURSIVE P P == P IN P /\ [][Next]_x",
            "",
            CYCLE,
        ),
        case(
            "RecursiveCycleOfTwo",
            r"Spec == LET RECURSIVE P, Q P == Q Q == P IN P /\ [][Next]_x",
            "",
            CYCLE,
        ),
        // a definition before the one a RECURSIVE declares may name it
        case(
            "RecursiveLater",
            r"Spec == LET RECURSIVE Q P == Q Q == Init /\ [][Next]_x IN P",
            "",
            TWO,
        ),
        case(
            "RecursiveLaterChain",
            r"Spec == LET RECURSIVE Q O == Q P == O Q == Init /\ [][Next]_x IN P",
            "",
            TWO,
        ),
        case(
            "RecursiveCycleAlone",
            r"Spec == LET RECURSIVE L L == L IN (Init /\ L) /\ [][Next]_x",
            "",
            CYCLE,
        ),
        // TLC sees through no RECURSIVE operator that takes arguments, so one that holds the
        // whole formula gives it no initial predicate, while one of state level is a predicate
        case(
            "RecursiveOperator",
            "RECURSIVE F(_)\nF(a) == Init /\\ [][Next /\\ a]_x\nSpec == F(TRUE)",
            "",
            Stops(151, "did not specify the initial state predicate"),
        ),
        case(
            "RecursiveOperatorLocal",
            r"Spec == LET RECURSIVE F(_) F(a) == Init /\ [][Next /\ a]_x IN F(TRUE)",
            "",
            Stops(151, "did not specify the initial state predicate"),
        ),
        case(
            "RecursiveOperatorState",
            "RECURSIVE F(_)\nF(a) == x = a\nSpec == F(0) /\\ [][Next]_x",
            "",
            TWO,
        ),
        case(
            "RecursiveOperatorCycle",
            "RECURSIVE F(_)\nF(a) == F(a)\nSpec == F(TRUE)",
            "",
            Refused("evaluation recursed deeper"),
        ),
        // fairness and other assumptions; without WF the spec may stutter
        interpreted(
            "Weak",
            r"Spec == LET N == Next IN Init /\ [][N]_x /\ WF_x(N)",
            FAIR,
            TWO,
        ),
        interpreted(
            "Strong",
            r"Spec == LET N == Next v == x IN Init /\ [][N]_v /\ SF_v(N)",
            FAIR,
            TWO,
        ),
        interpreted(
            "FairDefinition",
            r"Spec == LET N == Next F == WF_x(N) IN Init /\ [][N]_x /\ F",
            FAIR,
            TWO,
        ),
        interpreted(
            "FairQuantified",
            r"Spec == LET N(i) == Next /\ i = 1 IN Init /\ [][N(1)]_x /\ \A i \in {1} : WF_x(N(i))",
            FAIR,
            TWO,
        ),
        interpreted(
            "Unfair",
            r"Spec == LET N == Next IN Init /\ [][N]_x",
            FAIR,
            Stops(13, ""),
        ),
        interpreted(
            "Assumed",
            r"Spec == LET P == x = 1 IN Init /\ [][Next]_x /\ []<>P",
            FAIR,
            TWO,
        ),
        // operators applied to arguments
        case(
            "Applied",
            "F(a, v) == Init /\\ [][a /\\ x < 5]_v\nSpec == LET N == Next IN F(N, x)",
            "",
            TWO,
        ),
        // an argument is read in each state, and at the primes of its caller
        case(
            "StateArgument",
            "F(a) == Init /\\ [][x' = a]_x\nSpec == F((x + 1) % 4)",
            "",
            Holds(4, 5, 4),
        ),
        case(
            "PrimedArgument",
            "F(a) == Init /\\ [][x' \\in 0..3 /\\ a]_x\nSpec == F(x' = (x + 1) % 4)",
            "",
            Holds(4, 5, 4),
        ),
        case(
            "SameNames",
            "G(a, b) == b /\\ [][x' = a - x]_x\nF(b, a) == G(b + 0, a)\nSpec == F(1, Init)",
            "",
            TWO,
        ),
        case(
            "OperatorArgument",
            "F(Op(_)) == Init /\\ [][Op(1)]_x\nSt(k) == x' = k - x\nSpec == F(St)",
            INV,
            Fails("St"),
        ),
        case(
            "LambdaArgument",
            "F(Op(_)) == Init /\\ [][Op(1)]_x\nSpec == F(LAMBDA k : x' = k - x)",
            INV,
            Fails("LAMBDA"),
        ),
        // an operator parameter applied, through the operators that pass it on
        case(
            "ParameterApplied",
            "G(k) == Init /\\ [][x' = k - x]_x\nH(Op(_), k) == Op(k)\nF(Op(_), k) == H(Op, k)\n\
             Spec == LET L(k) == G(k) IN F(L, 1)",
            "",
            TWO,
        ),
        case(
            "ParameterFalse",
            "F(Op(_)) == Op(FALSE)\nSpec == Init /\\ [][Next]_x /\\ F(LAMBDA k : k)",
            "",
            Stops(151, "The spec is trivially false because FALSE is false."),
        ),
        case(
            "NestedApplication",
            "F(Op(_), a) == LET k == a + 1 IN Op(k)\n\
             G(m, j) == Init /\\ [][x' = (x + m - 1 + j - 2) % 4]_x\n\
             Spec == F(LAMBDA m : F(LAMBDA j : G(m, j), m), 1)",
            "",
            TWO,
        ),
        // ENABLED is a state predicate whatever it holds
        interpreted(
            "Enabled",
            r"Spec == LET N == Next IN Init /\ ENABLED N /\ [][N]_x",
            "",
            TWO,
        ),
        interpreted(
            "NotEnabled",
            r"Spec == LET N == x > 0 /\ Next IN Init /\ ENABLED N /\ [][N]_x",
            "",
            Holds(0, 0, 0),
        ),
        // instances
        case(
            "Instance",
            r"Spec == LET I == INSTANCE Flip WITH y <- x IN I!FInit /\ [][I!FNext]_x",
            "",
            TWO,
        ),
        case(
            "InstanceSpec",
            r"Spec == LET I == INSTANCE Flip WITH y <- x IN I!FSpec",
            "",
            TWO,
        ),
        case(
            "InstanceLocal",
            r"Spec == LET LOCAL I == INSTANCE Flip WITH y <- x IN I!FSpec",
            "",
            TWO,
        ),
        case(
            "InstanceApplied",
            r"Spec == LET I == INSTANCE Flip WITH y <- x IN I!FOf(Next)",
            "",
            TWO,
        ),
        // TLC sees through an application of an instance's operator, and keeps one inside the
        // substitutions whole
        case(
            "InstanceFalse",
            "I == INSTANCE Flip WITH y <- x\nSpec == Init /\\ [][Next]_x /\\ I!FSame(FALSE)",
            "",
            Stops(151, "The spec is trivially false because FALSE is false."),
        ),
        interpreted(
            "InstanceFalseWhole",
            "I == INSTANCE Flip WITH y <- x\nSpec == Init /\\ [][Next]_x /\\ I!FSameOf(FALSE)",
            "",
            Holds(0, 0, 0),
        ),
        case(
            "InstanceWhole",
            r"Spec == LET I == INSTANCE Flip WITH y <- x IN I!FOfNext",
            "",
            Stops(151, "did not specify the initial state predicate"),
        ),
        // constant conjuncts run in order, up to the first that fails
        printing(
            "Prints",
            r#"Spec == LET N == Next IN PrintT("a") /\ Init /\ PrintT("b") /\ [][N]_x"#,
            TWO,
            &["\"a\"", "\"b\""],
        ),
        printing(
            "PrintsArgument",
            "F(a) == Init /\\ a /\\ [][Next]_x\nSpec == F(PrintT(\"a\"))",
            TWO,
            &["\"a\""],
        ),
        case(
            "False",
            r"Spec == LET N == Next IN Init /\ FALSE /\ [][N]_x",
            "",
            Stops(151, "The spec is trivially false because FALSE is false."),
        ),
        case(
            "FalseBeforeBox",
            r"Spec == LET N == Next IN Init /\ Sane /\ [](x < 5) /\ [][N]_x",
            "",
            Stops(151, "The spec is trivially false because Sane is false."),
        ),
        interpreted(
            "FalseLocal",
            r"Spec == LET P == 1 > 2 N == Next IN Init /\ [][N]_x /\ P",
            "",
            Holds(0, 0, 0),
        ),
        case(
            "Number",
            r"Spec == LET P == 1 N == Next IN Init /\ [][N]_x /\ P",
            "",
            Stops(151, "The operator P, which equals 1,"),
        ),
        // []P is an error at the level SANY gives P, a parameter constant whatever it holds
        case(
            "Box",
            r"Spec == LET P == x < 5 IN Init /\ [][Next]_x /\ []P",
            "",
            Stops(255, ""),
        ),
        case(
            "BoxBeforeFalse",
            r"Spec == LET N == Next IN Init /\ [](x < 5) /\ Sane /\ [][N]_x",
            "",
            Stops(255, ""),
        ),
        case(
            "BoxParameter",
            "F(a) == Init /\\ [][Next]_x /\\ []a\nSpec == F(<>(x = 1))",
            "",
            Stops(255, ""),
        ),
        // the parts TLC finds missing, and errors in the ones it finds
        case(
            "NoInit",
            r"Spec == LET N == Next IN [][N]_x",
            "",
            Stops(151, "did not specify the initial state predicate"),
        ),
        interpreted(
            "NoNext",
            r"Spec == LET I == Init IN I",
            "",
            Stops(75, "No next state actions"),
        ),
        case(
            "InitError",
            r"Spec == LET I == x = 0 /\ 1 \div 0 = 1 IN I /\ [][Next]_x",
            "",
            Stops(75, ""),
        ),
        case(
            "NextError",
            r"Spec == LET N == x' = 1 \div x IN Init /\ [][N]_x",
            "",
            Stops(255, ""),
        ),
        // TLC overflows its stack on a cyclic subscript, and throws a ClassCastException on a
        // parameter where it names an action
        case(
            "CyclicSubscript",
            "Spec == LET RECURSIVE w\n  w == <<w, x>> IN Init /\\ [][Next]_w",
            "",
            Refused("cyclic action subscript"),
        ),
        case(
            "CastParameter",
            "F(a) == Init /\\ [][a]_x\nSpec == F(Next)",
            "",
            CAST,
        ),
        case(
            "CastDisjunct",
            "F(a) == Init /\\ [][a \\/ UNCHANGED x]_x\nSpec == LET N == Next IN F(N)",
            "",
            CAST,
        ),
        case(
            "CastOperator",
            "G(k) == x' = k\nF(Op(_), a) == Init /\\ [][Op(a)]_x\nSpec == F(G, 1 - x)",
            "",
            CAST,
        ),
        case(
            "CastSymbol",
            "F(Op(_, _)) == Init /\\ [][Op(1, 2)]_x\nSpec == F(<)",
            "",
            CAST,
        ),
        case(
            "CastMethod",
            "F(Op(_)) == Init /\\ [][Op(\"a\")]_x\nSpec == F(PrintT)",
            "",
            CAST,
        ),
        // a definition of the spec named as a Java method of a module it does not extend is
        // its own, and a module's definition with no method is seen through as one
        case(
            "MethodNamePassed",
            "Head(k) == x' = k - x\nF(Op(_)) == Init /\\ [][Op(1)]_x\nSpec == F(Head)",
            INV,
            Fails("Head"),
        ),
        case(
            "MethodNameApplied",
            "Head(k) == Init /\\ [][x' = k - x]_x\nSpec == Head(1)",
            "",
            TWO,
        ),
        case(
            "MethodNameFalse",
            "Head(k) == k\nSpec == Init /\\ [][Next]_x /\\ Head(FALSE)",
            "",
            Stops(151, "The spec is trivially false because FALSE is false."),
        ),
        case(
            "ModuleDefinition",
            "RT == INSTANCE RealTime WITH now <- x\nSpec == Init /\\ [][Next]_x /\\ RT!RTnow(0)",
            "",
            Refused("two [][Next]_vars parts"),
        ),
        // it finds a symbol of the language in a table of its own instead
        case(
            "LanguageSymbol",
            "F(Op(_, _)) == Init /\\ [][Op(x', 1 - x)]_x\nSpec == F(=)",
            "",
            TWO,
        ),
        case(
            "LanguageDisjunction",
            "F(Op(_, _)) == Init /\\ [][Op(Next, x' = 1 - x)]_x\nSpec == F(\\/)",
            "",
            Holds(2, 5, 2),
        ),
        // a definition around the parameter catches the exception, and is the action
        case(
            "Alias",
            "F(a) == LET L == a IN Init /\\ [][L]_x\nSpec == F(Next)",
            "",
            TWO,
        ),
        case(
            "AliasName",
            "F(a) == LET L == a IN Init /\\ [][L]_x\nSpec == F(Next)",
            INV,
            Fails("L"),
        ),
        case(
            "AliasConjunct",
            "F(a) == LET L == a IN Init /\\ [][L /\\ TRUE]_x\nSpec == F(Next)",
            "",
            TWO,
        ),
        // after the actions TLC had already found in it, which it keeps
        case(
            "AliasDisjunct",
            "F(a) == LET L == (Next /\\ TRUE) \\/ a IN Init /\\ [][L]_x\nSpec == F(Next)",
            "",
            Holds(2, 7, 2),
        ),
        case(
            "AliasApplied",
            "CONSTANT C\n\
             F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E p \\in 1..C : L(p)]_x\n\
             Spec == F(Next)",
            "CONSTANT C = 2\n",
            Holds(2, 13, 2),
        ),
        // where every argument evaluates, and every set it depends on
        case(
            "AliasComputed",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E p \\in 1..2 : L(p + 1)]_x\nSpec == F(Next)",
            "",
            Holds(2, 13, 2),
        ),
        case(
            "AliasDependent",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E i \\in {1, 2} : \\E p \\in 1..i : L(p)]_x\nSpec == F(Next)",
            "",
            Holds(2, 19, 2),
        ),
        case(
            "AliasThrough",
            "F(a, S) == LET M(k) == (Next /\\ k = k) \\/ a L(k) == \\E j \\in 1..k : M(j)\n           \
             IN Init /\\ [][\\E p \\in S : L(p)]_x\nSpec == F(Next, 1..2)",
            "",
            Holds(2, 19, 2),
        ),
        case(
            "AliasEmpty",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E p \\in {} : L(1 \\div 0)]_x\nSpec == F(Next)",
            "CHECK_DEADLOCK FALSE\n",
            Holds(1, 1, 1),
        ),
        // the call alone is the action where one fails, and an effect shows how often it runs
        case(
            "AliasUnread",
            "F(a) == LET L(k) == (Next /\\ TRUE) \\/ (x > 5 /\\ k = 1) \\/ a\n        \
             IN Init /\\ [][\\E p \\in 1..2 : L(1 \\div (p - 1))]_x\nSpec == F(Next)",
            "",
            Refused("TLC splits in part"),
        ),
        case(
            "AliasFails",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E p \\in 1..2 : L(CHOOSE y \\in {} : TRUE)]_x\nSpec == F(Next)",
            "",
            Refused("TLC splits in part"),
        ),
        case(
            "AliasSetFails",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E i \\in {1, 2} : \\E p \\in 1..(1 \\div (i - 1)) : L(p)]_x\nSpec == F(Next)",
            "",
            Refused("TLC splits in part"),
        ),
        printing(
            "AliasEffect",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][\\E p \\in 1..2 : L(PrintT(p))]_x\nSpec == F(Next)",
            Refused("TLC splits in part"),
            &["1", "2"],
        ),
        // only an argument or a domain decides it, not an effect beside them
        case(
            "AliasEffectUnused",
            "F(a) == Init /\\ [][LET U == PrintT(\"a\") L(k) == (Next /\\ k = k) \\/ a IN L(1)]_x\nSpec == F(Next)",
            "",
            Holds(2, 7, 2),
        ),
        printing(
            "AliasEffectInAction",
            "F(a) == Init /\\ [][LET L(k) == (Next /\\ PrintT(\"a\") /\\ k = k) \\/ a IN L(1)]_x\nSpec == F(Next)",
            Holds(2, 7, 2),
            &[A; 4],
        ),
        interpreted(
            "AliasEffectPassed",
            "P(k) == PrintT(\"a\")\nF(a) == LET L(k, Op(_)) == LET M(j) == (Next /\\ j = j) \\/ a IN M(k)\n        \
             IN Init /\\ [][L(1, P)]_x\nSpec == F(Next)",
            "",
            Holds(2, 7, 2),
        ),
        printing(
            "AliasEffectConstant",
            "K == IF PrintT(\"a\") THEN 1 ELSE 2\nF(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(K)]_x\nSpec == F(Next)",
            Holds(2, 7, 2),
            &[A; 1],
        ),
        printing(
            "AliasEffectRead",
            "F(a) == Init /\\ [][LET U == PrintT(\"a\") L(k) == (Next /\\ k = k) \\/ a IN L(U)]_x\nSpec == F(Next)",
            Refused("TLC splits in part"),
            &[A; 1],
        ),
        // TLC splits the action once the cfg is read, before the ASSUMEs
        printing(
            "AliasFailsAfterFalse",
            "K == PrintT(\"a\")\nF(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(CHOOSE y \\in {} : TRUE)]_x\n        \
             Spec == FALSE /\\ F(Next)",
            Stops(151, "The spec is trivially false because FALSE is false"),
            &[A; 1],
        ),
        case(
            "AliasEffectAfterFalse",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(PrintT(\"a\"))]_x\nSpec == FALSE /\\ F(Next)",
            "",
            Stops(151, "The spec is trivially false because FALSE is false"),
        ),
        case(
            "AliasAfterFalse",
            "F(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(1)]_x\nSpec == FALSE /\\ F(Next)",
            "",
            Stops(151, "The spec is trivially false because FALSE is false"),
        ),
        printing(
            "AliasFailsBeforeAssume",
            "K == PrintT(\"a\")\nASSUME PrintT(\"b\")\nF(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(CHOOSE y \\in {} : TRUE)]_x\n        \
             Spec == F(Next)",
            Refused("TLC splits in part"),
            &[A; 1],
        ),
        // TLC orders strings as it makes them, and the split makes "zz" first
        interpreted(
            "AliasMakesString",
            "LOCAL INSTANCE Sequences\nF(a) == LET L(k) == (Next /\\ k = k) \\/ a IN Init /\\ [][L(\"qleft_\" \\o \"qright_\")]_x\nSpec == F(Next)",
            "",
            Holds(2, 7, 2),
        ),
        printing(
            "AliasOrdersStrings",
            "LOCAL INSTANCE Sequences\nJoin(l, r) == l \\o r\nD(k) == Next /\\ k = k\nF(a) == LET L(k) == (Next /\\ k = k) \\/ a\n        \
             IN Init /\\ [][D(Join(\"z\", \"z\")) \\/ L(Join(\"a\", \"a\"))]_x\n        \
             Least == CHOOSE s \\in {Join(\"a\", \"a\"), Join(\"z\", \"z\")} : x = x\n        \
             I == Init /\\ (x = 0 => PrintT(Least))\nSpec == F(Next) /\\ I",
            Holds(2, 9, 2),
            &["\"zz\""],
        ),
        // TLC evaluates an argument, or a LET around the formula, again at each use
        printing(
            "EffectArgument",
            "F(a) == Init /\\ [][Next /\\ a]_x\nSpec == F(PrintT(\"a\"))",
            TWO,
            &[A; 2],
        ),
        printing(
            "EffectRepeated",
            "F(a) == Init /\\ [][Next /\\ a /\\ a]_x\nSpec == F(PrintT(\"a\"))",
            TWO,
            &[A; 4],
        ),
        printing(
            "EffectLambda",
            "F(Op(_)) == Init /\\ [][Next /\\ Op(\"a\")]_x\nSpec == F(LAMBDA k : PrintT(k))",
            TWO,
            &[A; 2],
        ),
        printing(
            "EffectOperator",
            "P(k) == PrintT(k)\nF(Op(_)) == Init /\\ [][Next /\\ Op(\"a\")]_x\nSpec == F(P)",
            TWO,
            &[A; 2],
        ),
        printing(
            "EffectInit",
            "F(a) == (Init /\\ (a \\/ a) /\\ a = a) /\\ [][Next]_x\nSpec == F(PrintT(\"a\"))",
            TWO,
            &[A; 3],
        ),
        Case {
            cfg: FAIR,
            ..printing(
                "EffectFair",
                "F(a) == Init /\\ [][Next]_x /\\ WF_x(Next /\\ a /\\ a)\nSpec == F(PrintT(\"a\"))",
                TWO,
                &[A; 12],
            )
        },
        Case {
            cfg: FAIR,
            ..printing(
                "EffectFairLocal",
                r#"Spec == LET L == PrintT("a") IN Init /\ [][Next]_x /\ WF_x(Next /\ L /\ L)"#,
                TWO,
                &[A; 12],
            )
        },
        printing(
            "EffectRecursive",
            r#"Spec == LET RECURSIVE L L == PrintT("a") IN (Init /\ (L \/ L) /\ L = L) /\ [][Next]_x"#,
            TWO,
            &[A; 3],
        ),
        printing(
            "EffectRecursiveLater",
            r#"Spec == LET RECURSIVE Q R == Q Q == PrintT("a") IN (Init /\ (R \/ R) /\ R = R) /\ [][Next]_x"#,
            TWO,
            &[A; 3],
        ),
        Case {
            cfg: FAIR,
            ..printing(
                "EffectRecursiveFair",
                "Spec == LET RECURSIVE L L == PrintT(\"a\")\n        \
                 IN Init /\\ [][Next]_x /\\ WF_x(Next /\\ L /\\ L)",
                TWO,
                &[A; 12],
            )
        },
        case(
            "EffectRecursiveCycle",
            r#"Spec == LET RECURSIVE L L == PrintT("a") /\ L IN (Init /\ L) /\ [][Next]_x"#,
            "",
            CYCLE,
        ),
        // while an operator the action applies keeps the value of its own argument
        printing(
            "EffectKept",
            "G(b) == b /\\ b\nF(a) == Init /\\ [][Next /\\ G(a)]_x\nSpec == F(PrintT(\"a\"))",
            TWO,
            &[A; 2],
        ),
        // operator symbols a LET defines, around an operator it applies or in an argument
        case(
            "Symbol",
            r"Spec == LET a \ominus b == a - b IN Init /\ [][x' = 1 \ominus x]_x",
            "",
            TWO,
        ),
        case(
            "SymbolArgument",
            "F(a) == Init /\\ [][x' = a]_x\nSpec == LET p \\ominus q == p - q IN F(1 \\ominus x)",
            "",
            TWO,
        ),
        case(
            "SymbolUnused",
            "F(a) == Init /\\ [][x' = a]_x\nSpec == LET p \\ominus q == p - q IN F(1 - x)",
            "",
            TWO,
        ),
        case(
            "SymbolInArgument",
            "F(a) == Init /\\ [][x' = a]_x\nSpec == F(LET p \\ominus q == p - q IN 1 \\ominus x)",
            "",
            TWO,
        ),
        case(
            "SymbolPassed",
            "p \\ominus q == x' = p - x + q\nF(Op(_, _)) == Init /\\ [][Op(1, 0)]_x\n\
             Spec == F(\\ominus)",
            "",
            TWO,
        ),
        // a definition of an instance has a meaning in each scope that reads it
        case(
            "InstanceTwice",
            "F(Op(_), a) == LET I == INSTANCE Flip WITH y <- x IN Op(a + I!FOne)\n\
             G(m) == Init /\\ [][x' = m - x]_x\nSpec == F(LAMBDA m : F(G, m - 2), 1)",
            "",
            TWO,
        ),
        case(
            "UnexpandedInstance",
            r"Spec == LET I == INSTANCE Flip WITH y <- x IN I!FFair",
            FAIR,
            Refused("which the interpreter does not expand"),
        ),
    ];

    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(
        dir.path().join("Flip.tla"),
        r"---- MODULE Flip ----
EXTENDS Integers
VARIABLE y
FInit == y = 0
FNext == y' = 1 - y
FSpec == FInit /\ [][FNext]_y
FOf(a) == FInit /\ [][a]_y
FOfNext == FOf(FNext)
FOne == 1
FSame(a) == a
FSameOf(a) == FSame(a)
FFair == FSpec /\ WF_y(FNext)
====
",
    )
    .unwrap();
    for c in &cases {
        // the instances that hold no fairness are read from a module without any
        let flip = dir.path().join(c.name);
        std::fs::create_dir(&flip).unwrap();
        let module = std::fs::read_to_string(dir.path().join("Flip.tla")).unwrap();
        let module = match c.name {
            "UnexpandedInstance" => module,
            _ => module.replace("FFair == FSpec /\\ WF_y(FNext)\n", ""),
        };
        std::fs::write(flip.join("Flip.tla"), module).unwrap();
        std::fs::write(
            flip.join("M.tla"),
            format!(
                r"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Flips == []<>(x = 1)
Sane == 1 > 2
Inv == x # 1
{}
====
",
                c.defs
            ),
        )
        .unwrap();
        std::fs::write(flip.join("M.cfg"), format!("SPECIFICATION Spec\n{}", c.cfg)).unwrap();
    }

    let check = |c: &Case, backend: &str| -> Option<String> {
        let spec = dir.path().join(c.name).join("M.tla");
        let spec = spec.to_str().expect("utf-8 path");
        let out = run(&["check", spec, "--cpu", "--cpu-backend", backend, "--json"]);
        let v = json(&out);
        let message = || v["error"]["message"].as_str().unwrap_or_default();
        let states = |n: usize| v["trace"].as_array().is_some_and(|t| t.len() == n);
        let (code, matches) = match c.answer {
            Holds(distinct, generated, depth) => (
                0,
                !v["stats"].is_null() && counts(&v) == (distinct, generated, depth),
            ),
            Fails(action) => (
                12,
                v["violation"]["property"] == "Inv"
                    && states(2)
                    && v["trace"][1]["vars"]["x"] == 1
                    && v["trace"][1]["action"] == action,
            ),
            Stops(code, m) => (code, m.is_empty() || message().contains(m)),
            Refused(m) => (
                1,
                v["result"] == "stopped"
                    && v["error"]["reason"] == "unsupported"
                    && v["stats"].is_null()
                    && message().contains(m),
            ),
        };
        let right = out.status.code() == Some(code)
            && matches
            && v["prints"] == serde_json::json!(c.prints);
        (!right).then(|| format!("{} on {backend}: {v}", c.name))
    };
    // cargo builds each model of the rustc runner, so it takes one case of each part
    let built = ["Both", "Subscript", "Split", "SameNames", "InstanceApplied"];
    let checks: Vec<_> = cases
        .iter()
        .flat_map(|c| {
            let backends = harness::active_rows(
                [
                    ("interp", true),
                    (AUTO_COLD, true),
                    ("jit", c.compiled),
                    ("rustc", built.contains(&c.name)),
                ],
                |row| row.0,
            );
            backends
                .into_iter()
                .filter_map(move |(b, on)| on.then_some((c, b)))
        })
        .collect();
    let failures: Vec<String> = checks
        .chunks(4)
        .flat_map(|chunk| {
            std::thread::scope(|scope| {
                let runs: Vec<_> = chunk
                    .iter()
                    .map(|&(c, b)| scope.spawn(move || check(c, b)))
                    .collect();
                runs.into_iter()
                    .filter_map(|r| r.join().expect("a check"))
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// What TLC 2026.12.01 (faafd17, one worker, `-Dtlc2.tool.impl.Tool.cdot=true`) gives for a
/// SPECIFICATION it splits without a top-level `[][Next]_v`, with or without checks that need
/// one, an action-level PROPERTY, a `\cdot` followed by more conjuncts, the states and levels
/// its actions read, an error in its first action after a branch that composes, a primed
/// variable read before Next assigns it, with or without a guard before it, an ALIAS and a
/// CONSTRAINT reading `TLCGet("level")`, a liveness search that prints stopping at its first
/// failure, and `Tail(<<>>)` in Init. The default check gives TLC's answer on every one, and
/// each compiled backend gives it too or stops with none
#[test]
fn spec_parts_action_properties_cdot_and_primes_match_tlc() {
    /// What a report says of the failure that stopped the check
    #[derive(Clone, Copy)]
    enum Says {
        /// The message holds this
        Message(&'static str),
        /// The field of the error, such as `action`, names this
        Names(&'static str, &'static str),
    }
    use Says::{Message, Names};
    /// What TLC reported: its exit code, and its counts on a pass
    struct Case {
        spec: &'static str,
        cfg: &'static str,
        code: i32,
        counts: Option<(u64, u64, u64)>,
        says: Option<Says>,
    }
    let case = |spec, cfg, code, counts, says| Case {
        spec,
        cfg,
        code,
        counts,
        says,
    };
    let cases = [
        // TLC_STATES_AND_NO_NEXT_ACTION, on the first state it would expand
        case("SpecParts", "SpecPartsInitOnly", 75, None, None),
        // an initial predicate PROPERTY needs no Next
        case("SpecParts", "SpecPartsInitOnlyStarts", 75, None, None),
        // TLC_CONFIG_MISSING_NEXT, before any state is computed
        case(
            "SpecParts",
            "SpecPartsInitOnlyInv",
            151,
            None,
            Some(Message("did not specify the next state predicate")),
        ),
        case(
            "SpecParts",
            "SpecPartsInitOnlyProp",
            151,
            None,
            Some(Message("did not specify the next state predicate")),
        ),
        case("SpecParts", "SpecPartsLetBoxed", 0, Some((2, 3, 2)), None),
        case(
            "SpecParts",
            "SpecPartsFalseConjunct",
            151,
            None,
            Some(Message(
                "The spec is trivially false because Sane is false.",
            )),
        ),
        case(
            "SpecParts",
            "SpecPartsVarSpec",
            151,
            None,
            Some(Message(
                "The operator x, which equals line 4, col 10 to line 4, col 10 of module SpecParts,\ncannot be used as a spec",
            )),
        ),
        case(
            "ActProp",
            "ActProp",
            151,
            None,
            Some(Message("The formula Grows is an action-level formula")),
        ),
        case("CdotRest", "CdotRest", 0, Some((2, 4, 2)), None),
        // the first action reads x' as x's current value, so x' = x holds there
        case("CdotState", "CdotStatePrior", 12, None, None),
        case("CdotState", "CdotStateEnabled", 0, Some((2, 5, 2)), None),
        // each step holds only where each action and conjunct reads TLC's level
        case("CdotState", "CdotStateLevel", 0, Some((3, 5, 3)), None),
        // TLC exits 255 for an error evaluating a [][A]_v property
        case("CdotAFail", "CdotAFailProp", 255, None, None),
        case(
            "CdotAFail",
            "CdotAFailEnabled",
            75,
            None,
            Some(Names("invariant", "CanCompose")),
        ),
        case(
            "PrimeOrder",
            "PrimeOrderReached",
            75,
            None,
            Some(Names("action", "Reached")),
        ),
        case(
            "PrimeOrder",
            "PrimeOrderUnreached",
            0,
            Some((1, 2, 1)),
            None,
        ),
        case(
            "PrimeUnguarded",
            "PrimeUnguarded",
            75,
            None,
            Some(Names("action", "Next")),
        ),
        // the invariant x = 0's successor fails, not the deadlock of x = 1 after it, and the
        // disjunct after the failing one never prints
        case("LiveFirst", "LiveFirst", 12, None, None),
        case("AliasLevel", "AliasLevel", 12, None, None),
        case("AliasLevel", "AliasLevelNext", 12, None, None),
        // the ACTION_CONSTRAINT reads the step's source level, so x = 2 is admitted from
        // x = 0 and its step to x = 4 fails the invariant
        case("CdotConstraint", "CdotConstraint", 12, None, None),
        // [][A \cdot B]_x is tested on the step to the pruned state, which it holds on and
        // [][A]_x does not
        case("CdotPruned", "CdotPruned", 0, Some((1, 3, 1)), None),
        case("CdotPruned", "CdotPrunedBad", 13, None, None),
        // TLC_CANT_HANDLE_CONJUNCT, an action outside [][Next]_v
        case(
            "SpecAction",
            "SpecAction",
            151,
            None,
            Some(Message("TLC cannot handle this conjunct of the spec")),
        ),
        // the cycle back to x = 0 meets a state that is not new, whose invariants hold only at
        // level 1
        case(
            "LiveRuntimeReturn",
            "LiveRuntimeReturn",
            0,
            Some((101, 102, 101)),
            None,
        ),
        // the first initial state fails, and the invariant never prints the second
        case("LiveRuntimeInit", "LiveRuntimeInit", 12, None, None),
        // the first initial state fails its initial property before the second's invariant
        // runs
        case("LiveInitProp", "LiveInitProp", 13, None, None),
        // x = 257, reached from initial states in two chunks, is checked once
        case(
            "LiveChunkShared",
            "LiveChunkShared",
            13,
            Some((258, 515, 2)),
            None,
        ),
        // the successors after the violating step are not generated
        case("LiveActionStops", "LiveActionStops", 13, None, None),
        // A's successor in a Boolean A \cdot B is at TLC's initial level
        case("CdotConstraintLevel", "CdotConstraintLevel", 12, None, None),
        // ENABLED Next is an initial predicate, so the spec has no next-state action
        case("SpecLevels", "SpecLevelsEnabled", 75, None, None),
        case(
            "SpecLevels",
            "SpecLevelsAngle",
            151,
            None,
            Some(Message("TLC cannot handle this conjunct of the spec")),
        ),
        case("SpecLevels", "SpecLevelsIgnore", 0, Some((2, 3, 2)), None),
        case("PropIgnoreArg", "PropIgnoreArg", 0, Some((2, 3, 2)), None),
        // the late y' read is never reached in the property, and is reached under ENABLED
        case(
            "CdotPrimeLate",
            "CdotPrimeLateProp",
            0,
            Some((2, 3, 2)),
            None,
        ),
        case(
            "CdotPrimeLate",
            "CdotPrimeLateEnabled",
            75,
            None,
            Some(Names("invariant", "Can")),
        ),
        // the second composition follows the first, and only the first's A counts
        case("CdotSeq", "CdotSeq", 0, Some((2, 3, 2)), None),
        case("CdotSeq", "CdotSeqInv", 12, None, None),
        // TLC keeps no state the CONSTRAINT rejects, and finds no behavior failing either
        // PROPERTY in what it keeps
        case("LevelLive", "LevelLive", 0, Some((3, 4, 3)), None),
        case("LevelLive", "LevelLiveViolated", 0, Some((3, 4, 3)), None),
        case(
            "InitTailEmpty",
            "InitTailEmpty",
            75,
            None,
            Some(Message("Attempted to apply Tail to the empty sequence")),
        ),
        // with x assigned, A \cdot B is a Boolean, false where B leaves x at 1, so Next's step
        // to x = 1 holds
        case("CdotAssigned", "CdotAssigned", 12, None, None),
        // a disjunction after every variable is assigned is a Boolean and forks no successor
        case("CdotAssigned", "CdotAssignedFork", 0, Some((2, 3, 2)), None),
        case("CdotAssigned", "CdotAssignedOr", 0, Some((2, 3, 2)), None),
        case(
            "SpecCall",
            "SpecCall",
            151,
            None,
            Some(Message(
                "The spec is trivially false because FALSE is false.",
            )),
        ),
        case(
            "SpecCall",
            "SpecCallDef",
            151,
            None,
            Some(Message("The spec is trivially false because F is false.")),
        ),
        case("SpecCall", "SpecCallState", 0, Some((2, 3, 2)), None),
        // WF over A \cdot B: enabled where B's x differs from A's, which x = 1 never is
        case("LiveCdotFair", "LiveCdotFair", 13, Some((2, 3, 2)), None),
        case("LiveCdotFair", "LiveCdotFairOn", 0, Some((3, 3, 3)), None),
        case(
            "LiveCdotFair",
            "LiveCdotFairOnBad",
            13,
            Some((3, 3, 3)),
            None,
        ),
        // each initial state's invariants, then its PROPERTIES' initial predicates in turn,
        // the states the CONSTRAINT prunes in their place among them
        case("LiveInitOrder", "LiveInitOrder", 13, None, None),
        case(
            "LiveInitOrder",
            "LiveInitOrderError",
            75,
            None,
            Some(Names("property", "FailsOnZero: initial predicate")),
        ),
        case("LiveInitOrder", "LiveInitOrderFalse", 13, None, None),
        case("LiveInitOrder", "LiveInitOrderKeptInv", 12, None, None),
        case("LiveInitOrder", "LiveInitOrderPruned", 13, None, None),
        case("LiveInitOrder", "LiveInitOrderPrunedInv", 13, None, None),
        case("LiveInitPropOrder", "LiveInitPropOrder", 13, None, None),
        case("LivePrunedOrder", "LivePrunedOrder", 13, None, None),
        case("LiveInitPrint", "LiveInitPrint", 13, None, None),
        // a composition in the first action of a Boolean composition is a Boolean
        case("CdotNested", "CdotNested", 13, None, None),
        case("CdotNested", "CdotNestedConstraint", 12, None, None),
        // the domain once, before the argument
        case("ActionFnOrder", "ActionFnOrder", 0, Some((2, 3, 2)), None),
    ];
    // the trace TLC reports, as x in each state, and the PROPERTY or invariant that fails
    let traced: &[(&str, &str, &[i64])] = &[
        ("LiveInitOrder", "NotZero", &[0]),
        ("LiveInitOrderFalse", "NotZero", &[0]),
        ("LiveInitOrderKeptInv", "NotZero", &[0]),
        ("LiveInitOrderPruned", "NotOne", &[1]),
        ("LiveInitOrderPrunedInv", "NotZero", &[0]),
        ("LiveInitPropOrder", "First", &[0]),
        ("LivePrunedOrder", "Initially", &[0]),
        ("LiveInitPrint", "Initially", &[0]),
        ("CdotNested", "Prop", &[0, 1]),
        ("CdotNestedConstraint", "Inv", &[0, 1, 2]),
    ];
    // TLC's distinct and generated states at a violation; its depth there is the trace's
    let stopped: &[(&str, u64, u64)] = &[
        ("LiveActionStops", 2, 2),
        ("CdotNested", 2, 2),
        ("CdotNestedConstraint", 2, 3),
        ("CdotAssigned", 2, 2),
        ("CdotAFailEnabled", 1, 1),
        ("CdotAFailProp", 2, 2),
        ("CdotPrimeLateEnabled", 1, 1),
        ("CdotPrunedBad", 1, 3),
    ];
    // cfgs checked under --compact and --spill too, which store the states another way
    let stored = [
        "AliasLevelNext",
        "CdotAssignedOr",
        "CdotStateEnabled",
        "CdotAFailProp",
        "CdotAFailEnabled",
        "CdotPruned",
        "CdotPrunedBad",
        "CdotPrimeLateEnabled",
        "CdotAssigned",
        "LiveCdotFair",
        "LiveCdotFairOn",
        "LiveCdotFairOnBad",
        "CdotNested",
        "CdotNestedConstraint",
    ];
    // cfgs only the interpreter answers: each compiled backend stops with no answer
    let interpreted = [
        "SpecPartsInitOnly",
        "SpecPartsInitOnlyStarts",
        "CdotStateLevel",
        "LiveFirst",
        "CdotConstraint",
        "LiveRuntimeReturn",
        "LiveRuntimeInit",
        "LiveInitProp",
        "LiveChunkShared",
        "LiveActionStops",
        "CdotConstraintLevel",
        "SpecLevelsEnabled",
        "LevelLive",
        "LevelLiveViolated",
        "LiveInitPropOrder",
        "LivePrunedOrder",
        "LiveInitPrint",
        "ActionFnOrder",
    ];
    // the totals of a finished search, or those where a failure stopped it
    let at = |v: &Value| -> Value {
        (["stats", "stopped_bfs", "compiled_bfs"].iter())
            .map(|k| v[k].clone())
            .find(|s| !s.is_null())
            .unwrap_or_default()
    };
    let at = &at;
    let spill = tempfile::tempdir().expect("a temporary directory");
    let spill = spill.path().to_str().expect("utf-8 path");
    // each check loads a runner and may launch cargo, so bound the number of live processes
    let interpreted = &interpreted;
    let checks: Vec<_> = cases
        .iter()
        .flat_map(|c| {
            harness::active_backends(&[AUTO_COLD, "jit", "rustc"])
                .into_iter()
                .map(move |b| (c, b))
        })
        .flat_map(|(c, b)| {
            let modes: &[&str] = if stored.contains(&c.cfg) && b != AUTO_COLD {
                &["exact", "compact", "spill"]
            } else {
                &["exact"]
            };
            modes.iter().map(move |m| (c, b, *m))
        })
        .collect();
    let failures: Vec<String> = checks
        .chunks(4)
        .flat_map(|chunk| {
            std::thread::scope(|scope| {
                let runs: Vec<_> = chunk
                    .iter()
                    .map(|&(c, backend, mode)| {
                        scope.spawn(move || {
                            let spec = format!("specs/regress/{}.tla", c.spec);
                            let cfg = format!("specs/regress/{}.cfg", c.cfg);
                            let dir = format!("{spill}/{}-{backend}", c.cfg);
                            let mut args = vec![
                                "check",
                                &spec,
                                &cfg,
                                "--cpu",
                                "--cpu-backend",
                                backend,
                                "--json",
                            ];
                            match mode {
                                "compact" => args.extend(["--compact", "64"]),
                                "spill" => args.extend([
                                    "--compact",
                                    "64",
                                    "--spill",
                                    &dir,
                                    "--spill-ram",
                                    "0",
                                ]),
                                _ => {}
                            }
                            let out = run(&args);
                            let v = json(&out);
                            if interpreted.contains(&c.cfg) && backend != AUTO_COLD {
                                let answers = [
                                    "stats",
                                    "stopped_bfs",
                                    "compiled_bfs",
                                    "violation",
                                    "trace",
                                    "lasso_trace",
                                ];
                                let stopped = out.status.code() == Some(1)
                                    && v["result"] == "stopped"
                                    && v["error"]["reason"] == "unsupported"
                                    && answers.iter().all(|k| v[k].is_null())
                                    && v["prints"] == serde_json::json!([]);
                                return (!stopped).then(|| {
                                    format!("{} {backend} {mode}: not a clean stop: {v}", c.cfg)
                                });
                            }
                            let mut why = Vec::new();
                            if out.status.code() != Some(c.code) {
                                why.push(format!("exit {:?}, TLC {}", out.status.code(), c.code));
                            }
                            if let Some(want) = c.counts
                                && (at(&v).is_null() || counts(&v) != want)
                            {
                                why.push(format!("counts {}, TLC {want:?}", at(&v)));
                            }
                            let said = match c.says {
                                None => true,
                                Some(Message(m)) => v["error"]["message"]
                                    .as_str()
                                    .is_some_and(|e| e.contains(m)),
                                Some(Names(field, name)) => v["error"][field] == name,
                            };
                            if !said {
                                why.push(format!("error {}, not TLC's", v["error"]));
                            }
                            if c.cfg == "LiveFirst" && v["prints"] != serde_json::json!([]) {
                                why.push(format!("prints {}, TLC none", v["prints"]));
                            }
                            if let Some(&(_, name, xs)) = traced.iter().find(|t| t.0 == c.cfg) {
                                let failed = v["violation"]["property"].as_str();
                                let trace: Vec<Value> = v["trace"]
                                    .as_array()
                                    .map(|t| t.iter().map(|s| s["vars"]["x"].clone()).collect())
                                    .unwrap_or_default();
                                let want: Vec<Value> = xs.iter().map(|&x| Value::from(x)).collect();
                                if failed != Some(name) || trace != want {
                                    why.push(format!(
                                        "failed {failed:?} on {trace:?}, TLC {name} on x = {xs:?}"
                                    ));
                                }
                            }
                            if let Some(&(_, distinct, generated)) =
                                stopped.iter().find(|t| t.0 == c.cfg)
                                && (at(&v)["distinct"] != distinct
                                    || at(&v)["generated"] != generated)
                            {
                                why.push(format!(
                                    "stats {}, TLC {distinct} distinct of {generated} generated",
                                    at(&v)
                                ));
                            }
                            if matches!(c.cfg, "LiveRuntimeInit" | "LiveInitProp" | "LiveInitPrint")
                                && v["prints"] != serde_json::json!(["0"])
                            {
                                why.push(format!("prints {}, TLC 0", v["prints"]));
                            }
                            if c.cfg == "LiveChunkShared"
                                && v["prints"] != serde_json::json!(["\"check 257\""])
                            {
                                why.push(format!("prints {}, TLC \"check 257\" once", v["prints"]));
                            }
                            if c.cfg == "AliasLevelNext" {
                                // the primed level and x' are the next state's, and the last state's
                                // next is itself
                                let vars = |k: &str| -> Vec<Value> {
                                    v["trace"]
                                        .as_array()
                                        .map(|t| t.iter().map(|s| s["vars"][k].clone()).collect())
                                        .unwrap_or_default()
                                };
                                if vars("after") != [2, 3, 4, 4].map(Value::from)
                                    || vars("nextX") != [1, 2, 3, 3].map(Value::from)
                                {
                                    why.push(format!(
                                        "ALIAS after {:?} nextX {:?}, TLC 2,3,4,4 and 1,2,3,3",
                                        vars("after"),
                                        vars("nextX")
                                    ));
                                }
                            }
                            if c.cfg == "AliasLevel" {
                                // TLC prints each state's level, 1 to 4, through the ALIAS
                                let levels: Vec<Value> = v["trace"]
                                    .as_array()
                                    .map(|t| t.iter().map(|s| s["vars"]["level"].clone()).collect())
                                    .unwrap_or_default();
                                if levels != [1, 2, 3, 4].map(Value::from) {
                                    why.push(format!("ALIAS levels {levels:?}, TLC 1 to 4"));
                                }
                            }
                            (!why.is_empty()).then(|| {
                                format!("{} {backend} {mode}: {}: {v}", c.cfg, why.join("; "))
                            })
                        })
                    })
                    .collect();
                runs.into_iter()
                    .filter_map(|r| r.join().expect("a check"))
                    .collect::<Vec<_>>()
            })
        })
        .collect();
    assert!(failures.is_empty(), "{failures:#?}");
}

/// A print in Next beside fairness that evaluates Next again is refused by the compiled
/// searches. The interpreter, which the default backend turns to with tier 0 on or off,
/// follows TLC's exact `OrderOfSolution` schedule and repeats the two steps on both trace
/// walks after the four prints per expanded state
#[test]
fn printt_with_fairness_is_refused() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(
        dir.path().join("PrintLive.tla"),
        "---- MODULE PrintLive ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ PrintT(x) /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nDone == <>(x = 2)\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("PrintLive.cfg"),
        "SPECIFICATION Spec\nPROPERTY Done\n",
    )
    .expect("write the cfg");
    let spec = dir.path().join("PrintLive.tla");
    let cfg = dir.path().join("PrintLive.cfg");
    let files = [spec.to_str().unwrap(), cfg.to_str().unwrap()];
    assert_compiled_declines(&files, Decline::Effect, &[]);

    let args = [&["check"][..], &files, &["--cpu", "--no-cache", "--json"]].concat();
    for out in [run(&args), tier0(&args).output().expect("run warpspec")] {
        let tv = json(&out);
        assert_eq!(out.status.code(), Some(11), "{tv}");
        assert_eq!(tv["result"], "deadlock", "{tv}");
        assert_eq!(
            tv["prints"],
            serde_json::json!(["0", "0", "0", "0", "1", "1", "1", "1", "0", "1", "0", "1"]),
            "{tv}"
        );
    }
}

/// A recursion over a runtime value too deep for the compiler is refused with the line that
/// defines the operator, by a check and by `gen`, and the interpreter answers it with TLC's counts
#[test]
fn runtime_recursion_refusal_names_the_definition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = |name: &str| dir.path().join(name).display().to_string();
    let (spec, cfg) = (file("Main.tla"), file("Main.cfg"));
    let body = "EXTENDS Integers\nVARIABLE x\nRECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)\nInit == x = 0\nNext == x' = IF x >= 993 THEN x - 993 ELSE x + 7\nTypeOK == x \\in 0..999\nInv == Sum(x) >= 0";
    std::fs::write(&spec, format!("---- MODULE Main ----\n{body}\n====\n")).expect("spec");
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
    )
    .expect("cfg");
    let named = "unbounded recursion in Sum (Main.tla:5:1): ";

    let jit = run(&["check", &spec, "--cpu-backend", "jit", "--json"]);
    assert_stopped("jit", &jit, &json(&jit), ("generation", named));
    let generated = run(&["gen", &spec, &cfg, &file("out.rs")]);
    assert_eq!(generated.status.code(), Some(1));
    let err = String::from_utf8_lossy(&generated.stderr);
    assert!(err.contains(named), "{err}");

    for backend in ["interp", "auto"] {
        let out = run(&["check", &spec, "--cpu", "--cpu-backend", backend, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1000, 1001, 1000), "{backend}: {v}");
    }
}

/// A recursion that never ends stops the check with the operator that does not end, not the
/// helper its last call entered, wherever it is defined
#[test]
fn an_endless_recursion_is_named() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Endless.tla").display().to_string();
    std::fs::write(
        dir.path().join("Endless.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .expect("cfg");
    for (definitions, inv, named) in [
        (
            "RECURSIVE Down(_)\nStep(n) == n + 1\nDown(n) == IF n < 0 THEN 0 ELSE Down(Step(n))",
            "Down(x) = 0",
            "in Down (Endless.tla:6:1)",
        ),
        (
            "Walk(n) ==\n  LET RECURSIVE Go(_)\n      Go(m) == IF m < 0 THEN 0 ELSE Go(m + 1)\n  IN Go(n)",
            "Walk(x) = 0",
            "in Go (Endless.tla:6:7)",
        ),
    ] {
        let text = format!(
            "---- MODULE Endless ----\nEXTENDS Integers\nVARIABLE x\n{definitions}\nInit == x = 0\nNext == x' = 1 - x\nInv == {inv}\n====\n"
        );
        std::fs::write(&spec, text).expect("spec");
        for backend in ["interp", "jit", "auto"] {
            let out = run(&["check", &spec, "--cpu", "--cpu-backend", backend, "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(message.contains(named), "{backend}: {v}");
        }
    }
}

/// A recursion that never ends stops the check with its operator in every part of a model that
/// can call it. TLC overflows its Java stack there, with an exit that depends on the part
#[test]
fn an_endless_recursion_is_named_wherever_it_is_called() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("Endless.tla").display().to_string();
    let (zero, flip) = ("x = 0", "x' = 1 - x");
    let called = "P == Down(x) = 0";
    for (part, init, next, definition) in [
        ("", "x = Down(0)", flip, ""),
        ("", zero, "x' = Down(x)", ""),
        ("", zero, flip, "ASSUME Down(0) = 0"),
        ("INVARIANT P", zero, flip, called),
        ("CONSTRAINT P", zero, flip, called),
        ("ACTION_CONSTRAINT P", zero, flip, called),
        ("VIEW P", zero, flip, "P == Down(x)"),
        ("PROPERTY P", zero, flip, "P == [](Down(x) = 0)"),
        ("PROPERTY P", zero, flip, "P == <>(Down(x) = 0)"),
        ("PROPERTY P", zero, flip, "P == [][Down(x) = 0]_x"),
        ("POSTCONDITION P", zero, flip, "P == Down(0) = 0"),
    ] {
        let case = format!("{part} {init} {next} {definition}");
        let text = format!(
            "---- MODULE Endless ----\nEXTENDS Integers\nVARIABLE x\nRECURSIVE Down(_)\nDown(n) == IF n < 0 THEN 0 ELSE Down(n + 1)\n{definition}\nInit == {init}\nNext == {next}\n====\n"
        );
        std::fs::write(&spec, text).expect("spec");
        std::fs::write(
            dir.path().join("Endless.cfg"),
            format!("INIT Init\nNEXT Next\n{part}\n"),
        )
        .expect("cfg");
        for backend in ["interp", "jit", "auto"] {
            let out = run(&["check", &spec, "--cpu", "--cpu-backend", backend, "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{case} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{case} {backend}: {v}");
            // a compiled step stops with the limit it passed, which holds no operator
            if backend == "jit" && next != flip {
                let limit = &v["error"]["cause"]["at"];
                assert_eq!(limit, "recursion_depth", "{case} {backend}: {v}");
                continue;
            }
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(
                message.contains("in Down (Endless.tla:5:1)"),
                "{case} {backend}: {v}"
            );
        }
    }
}

/// Tree and mutual recursion that walks a ledger the state holds, whose calls may reach
/// themselves as far as the generator can tell, is staged to a bound and matches TLC's counts.
/// A call nothing bounds reports what fails in its own body before it calls itself
#[test]
fn recursion_walking_state_data_matches_tlc() {
    for (dir, spec, code, totals) in [
        ("specs/regress", "RecDataWalk", 0, (36, 469, 3)),
        ("specs/regress", "RecTreeSplit", 0, (27, 38, 16)),
        ("tests/specs/tlc", "RecFaultOrder", 14, (2, 2, 2)),
    ] {
        for backend in ["jit", AUTO_COLD] {
            let (tla, cfg) = (format!("{dir}/{spec}.tla"), format!("{dir}/{spec}.cfg"));
            let args = ["check", &tla, &cfg, "--cpu", "--cpu-backend", backend];
            let out = run(&[&args[..], &["--json"]].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(code), "{spec} on {backend}: {v}");
            assert_eq!(counts(&v), totals, "{spec} on {backend}: {v}");
        }
    }
}

/// A function of thousands of keys is answered by the JIT and by the default check in a table
/// of fixed size, which has no other engine to turn to, and the error is the one of the first
/// entry that fails
#[test]
fn a_function_of_thousands_of_keys_matches_tlc() {
    for (spec, cfg, error, totals) in [
        ("FixedKeys", "FixedKeys", None, (4, 4, 4)),
        (
            "FixedKeysFail",
            "FixedKeysFailAssert",
            Some(
                "The first argument of Assert evaluated to FALSE; the second argument was:\n\"asserted\"",
            ),
            (3, 3, 3),
        ),
        (
            "FixedKeysFail",
            "FixedKeysFailDivide",
            Some("The second argument of \\div is 0."),
            (3, 3, 3),
        ),
    ] {
        for engine in [&["--cpu-backend", "jit"][..], &["--compact", "1024"]] {
            let tla = format!("tests/specs/{spec}.tla");
            let path = format!("tests/specs/{cfg}.cfg");
            let out = run(&[&["check", &tla, &path, "--cpu", "--json"], engine].concat());
            let v = json(&out);
            let code = if error.is_some() { 75 } else { 0 };
            assert_eq!(out.status.code(), Some(code), "{cfg} with {engine:?}: {v}");
            assert_eq!(counts(&v), totals, "{cfg} with {engine:?}: {v}");
            assert_eq!(
                v["error"]["message"].as_str(),
                error,
                "{cfg} with {engine:?}: {v}"
            );
        }
    }
}

#[test]
fn initial_errors_show_only_the_state_attached_by_tlc() {
    for (spec, cfg, totals, vars) in [
        ("MapCmpErr", "MapCmpErrInSeq", (2, 2, 1), None),
        (
            "ViewEvalError",
            "ViewEvalErrorNat",
            (0, 1, 1),
            Some(serde_json::json!({"x":0,"steps":0})),
        ),
    ] {
        for backend in ["interp", AUTO_COLD] {
            for display in [&[][..], &["--no-trace"]] {
                let p = format!("specs/regress/{spec}.tla");
                let c = format!("specs/regress/{cfg}.cfg");
                let args = ["check", &p, &c, "--cpu", "--cpu-backend", backend];
                let out = run(&[&args[..], display, &["--json"]].concat());
                let v = json(&out);
                assert_eq!(out.status.code(), Some(75), "{v}");
                assert_eq!(counts(&v), totals, "{v}");
                let text = run(&[&args[..], display].concat());
                assert_eq!(text.status.code(), Some(75));
                let text = stdout(&text);
                assert!(!text.contains("State 1:"), "{text}");
                if let Some(vars) = &vars
                    && display.is_empty()
                {
                    assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{v}");
                    assert_eq!(&v["trace"][0]["vars"], vars, "{v}");
                    assert!(
                        text.contains("While working on the initial state:")
                            && text.contains("steps = 0")
                            && text.contains("x = 0"),
                        "{text}"
                    );
                } else {
                    assert!(v["trace"].is_null(), "{v}");
                    assert!(
                        !text.contains("While working on the initial state:"),
                        "{text}"
                    );
                }
            }
        }
    }
}

/// The VIEW fails on Init's second state (ViewEvalErrorInit), or on its first, so that no
/// initial state is kept (ViewEvalErrorNat): TLC's exit 75, message and counts
#[test]
fn view_error_on_an_initial_state_exits_75() {
    let argument = "Attempted to apply function:\n(0 :> 0 @@ 1 :> 10 @@ 2 :> 20 @@ 3 :> 30)\n\
                    to argument 4, which is not in the domain of the function.";
    for (cfg, backend, message, tlc) in harness::active_rows(
        [
            ("ViewEvalErrorInit", "jit", argument, (1, 2, 1)),
            ("ViewEvalErrorInit", "rustc", argument, (1, 2, 1)),
            (
                "ViewEvalErrorNat",
                AUTO_COLD,
                "TLC has found a state in which the value of a variable contains Nat",
                (0, 1, 1),
            ),
        ],
        |row| row.1,
    ) {
        let out = run(&[
            "check",
            "specs/regress/ViewEvalError.tla",
            &format!("specs/regress/{cfg}.cfg"),
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{cfg} {backend}: {v}");
        assert_eq!(v["result"], "error", "{cfg} {backend}");
        assert_eq!(v["error"]["kind"], "view_evaluation", "{cfg} {backend}");
        assert_eq!(v["error"]["message"], message, "{cfg} {backend}");
        assert_eq!(counts(&v), tlc, "{cfg} {backend}: {v}");
        assert!(
            !v["error"]["hint"].to_string().contains("--int-bits"),
            "{cfg} {backend}: {v}"
        );
    }
}

/// Liveness under a VIEW walks the graph of views, as TLC does: Done fails by stuttering
/// at x = 2, the last new view, with TLC's counts (2 distinct, 3 generated, depth 2)
#[test]
fn view_liveness_finds_tlcs_counterexample() {
    for backend in harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/Countdown.tla",
            "tests/specs/CountdownViewLive.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["result"], "violation", "{v}");
        assert_eq!(v["violation"]["property"], "Done", "{v}");
        let stats = &v["stats"];
        assert_eq!(
            (&stats["distinct"], &stats["generated"], &stats["depth"]),
            (
                &serde_json::json!(2),
                &serde_json::json!(3),
                &serde_json::json!(2)
            ),
            "{v}"
        );
    }
}

/// Every CPU backend checks liveness PROPERTIES on TLC's graph of views, so a VIEW model with
/// them gives TLC's verdict, counts and lasso on the default backend, the JIT, the rustc
/// runner and tier 0 alike, and `--skip-liveness` checks its safety alone
#[test]
fn view_liveness_runs_on_every_cpu_backend() {
    let args = [
        "check",
        "tests/specs/Countdown.tla",
        "tests/specs/CountdownViewLive.cfg",
        "--cpu",
        "--json",
    ];
    // each state of the lasso, the closing step last, by its variables and action
    let steps = |v: &Value| -> Vec<(Value, Value)> {
        let l = &v["lasso_trace"];
        ["stem", "cycle"]
            .iter()
            .flat_map(|k| l[k].as_array().cloned().unwrap_or_default())
            .map(|s| (s["vars"].clone(), s["action"].clone()))
            .chain([(
                l["back_to"]["state"].clone(),
                l["back_to"]["action"].clone(),
            )])
            .collect()
    };
    let interp = json(&run(&[&args[..], &["--cpu-backend", "interp"]].concat()));
    assert!(steps(&interp).len() > 1, "{interp}");
    for (backend, ran) in harness::active_rows(
        [
            (&[][..], "jit"),
            (&["--cpu-backend", "jit"], "jit"),
            (&["--cpu-backend", "rustc"], "rustc"),
            (&["--cpu-backend", "interp"], "interp"),
        ],
        |row| row.1,
    ) {
        let out = run(&[&args[..], backend].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(13), "{backend:?}: {v}");
        assert_eq!(v["cpu_backend"], ran, "{backend:?}: {v}");
        assert_eq!(v["violation"]["property"], "Done", "{backend:?}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend:?}: {v}");
        assert_eq!(steps(&v), steps(&interp), "{backend:?}: {v}");
    }
    let out = run(&[&args[..], &["--skip-liveness"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (2, 3, 2), "{v}");
}

/// A function set too large to list stops the ASSUME that lists it at once, as TLC does (exit
/// 10), rather than listing it until memory runs out
#[test]
fn a_function_set_too_large_to_list_is_refused_with_its_size() {
    let out = run(&[
        "check",
        "specs/regress/FuncSetTooMany.tla",
        "specs/regress/FuncSetTooMany.cfg",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(10), "{v}");
    assert_eq!(v["error"]["kind"], "assumption", "{v}");
    assert_eq!(
        v["error"]["message"],
        "ASSUME at line 6, col 8 to line 6, col 43 of module FuncSetTooMany: Attempted to \
         construct a set with too many elements (>1000000).",
        "{v}"
    );
    assert!(v["stats"].is_null(), "{v}");
}

/// TLC's counts for models whose generation once ran out of memory: an Init over a filter
/// of 80,600 records, written as runs of states, on each compiled backend; and the
/// permutations of a runtime sequence, as Quicksort's PermsOf takes them, which only the
/// interpreter enumerates
#[test]
fn wide_inits_and_runtime_permutations_match_tlc() {
    // TLC 2026.11.28: (distinct, generated, depth)
    for (spec, backend, want) in harness::active_rows(
        [
            ("InitFilterRuns", "jit", (80601, 160800, 2)),
            ("InitFilterRuns", "rustc", (80601, 160800, 2)),
            ("PermsOfRuntime", "interp", (120, 588, 1)),
        ],
        |row| row.1,
    ) {
        let tla = format!("specs/regress/{spec}.tla");
        let cfg = format!("specs/regress/{spec}.cfg");
        let out = run(&[
            "check",
            &tla,
            &cfg,
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{spec} {backend}: {v}");
        let s = &v["stats"];
        assert_eq!(
            (&s["distinct"], &s["generated"], &s["depth"]),
            (&want.0.into(), &want.1.into(), &want.2.into()),
            "{spec} {backend}: {v}"
        );
    }
    // the functions from a sequence's domain to itself, whose size the state decides
    declined_then_answered(
        "specs/regress/PermsOfRuntime.tla",
        (
            "generation",
            "set size: no bound proves a set build stays within TLC's limit of 1000000",
        ),
        0,
        (120, 588, 1),
    );
}

/// TLC keeps the first state found with each view: x = 1 repeats x = 3's parity, so the
/// countdown stops there with TLC's counts and never deadlocks
/// The backends that check a VIEW on this machine: each CPU backend, single-threaded so the
/// state kept for each view is the first in Next's order, and Metal where it is built
fn view_backends() -> Vec<(&'static str, Vec<&'static str>)> {
    let mut b: Vec<(&str, Vec<&str>)> = harness::active_backends(&["jit", "rustc"])
        .into_iter()
        .map(|c| (c, vec!["--cpu", "--cpu-backend", c, "--threads", "1"]))
        .collect();
    if cfg!(all(target_os = "macos", feature = "metal")) {
        b.push(("metal", vec!["--gpu"]));
    }
    b
}

/// Every successor of x = 0 shares one view and all but x = 1 violate Inv
/// (tests/specs/ViewShared.tla): TLC with one worker keeps x = 1 and passes with 2
/// distinct states of 17 generated. Every backend does the same, the GPU too: one parent's
/// successors come from one call in Next's order, so the first, x = 1, takes the view
#[test]
fn a_view_shared_by_a_violating_state_passes_as_tlc() {
    let tla = "tests/specs/ViewShared.tla";
    let cfg = "tests/specs/ViewShared.cfg";
    for (backend, flags) in view_backends() {
        let runs = if backend == "metal" { 8 } else { 1 };
        for _ in 0..runs {
            let out = run(&[&["check", tla, cfg, "--json"][..], &flags].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (2, 17, 2), "{backend}: {v}");
        }
    }
}

/// Two distinct frontier states at depth 1 (x = 1 and x = 2) both transition to depth-2
/// states sharing one view (tests/specs/ViewSharedFrontier.tla): TLC with one worker
/// expands x = 1 first, keeps (1, 1) for the shared view, and passes with 3 distinct states
/// of 4 generated at depth 2. Every backend, Metal included, selects the earliest parent in
/// TLC's order and passes with the same counts
#[test]
fn two_frontier_states_with_a_shared_view_match_tlc() {
    let tla = "tests/specs/ViewSharedFrontier.tla";
    let cfg = "tests/specs/ViewSharedFrontier.cfg";
    for (backend, flags) in view_backends() {
        let runs = if backend == "metal" { 8 } else { 1 };
        for _ in 0..runs {
            let out = run(&[&["check", tla, cfg, "--json"][..], &flags].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (3, 4, 2), "{backend}: {v}");
        }
    }
}

/// ViewSharedFrontier with Inv turned around (tests/specs/ViewFrontierFail.tla): TLC with
/// one worker keeps (1, 1), x = 1's successor, for the shared view and reports it violating
/// Inv (exit 12). Every backend, Metal included, selects the earliest parent in TLC's order
/// and reports the same violation and trace
#[test]
fn two_frontier_states_with_a_shared_view_fail_as_tlc() {
    let tla = "tests/specs/ViewFrontierFail.tla";
    let cfg = "tests/specs/ViewFrontierFail.cfg";
    for (backend, flags) in view_backends() {
        let runs = if backend == "metal" { 8 } else { 1 };
        for _ in 0..runs {
            let out = run(&[&["check", tla, cfg, "--json"][..], &flags].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
            let steps: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| (s["vars"]["x"].as_u64(), s["vars"]["y"].as_u64()))
                .collect();
            assert_eq!(
                steps,
                [(Some(1), Some(0)), (Some(1), Some(1))],
                "{backend}: {v}"
            );
        }
    }
}

/// One worker under a VIEW gives TLC's verdicts on ViewSharedFrontier (pass, 3 of 4) and
/// ViewFrontierFail (exit 12): on one CPU thread under `--cpu`, and wherever the check runs
/// under `--threads 1` alone, which takes no backend out, or beside `--gpu` where one is there
#[test]
fn one_worker_under_a_view_checks_on_the_cpu() {
    let mut runs = vec![
        (&["--threads", "1", "--cpu"][..], Some("cpu")),
        (&["--threads", "1"][..], None),
    ];
    if cfg!(all(target_os = "macos", feature = "metal")) {
        runs.push((&["--threads", "1", "--gpu"][..], Some("metal")));
    }
    for (name, exit) in [("ViewSharedFrontier", 0), ("ViewFrontierFail", 12)] {
        let tla = format!("tests/specs/{name}.tla");
        let cfg = format!("tests/specs/{name}.cfg");
        for (flags, backend) in &runs {
            let out = run(&[&["check", &tla, &cfg, "--json"][..], flags].concat());
            let v = json(&out);
            let at = format!("{name} {flags:?}");
            assert_eq!(out.status.code(), Some(exit), "{at}: {v}");
            if let Some(backend) = backend {
                assert_eq!(v["backend"], *backend, "{at}: {v}");
            }
            if *backend == Some("cpu") {
                assert_eq!(v["threads"], 1, "{at}: {v}");
            }
            if exit == 0 {
                assert_eq!(counts(&v), (3, 4, 2), "{at}: {v}");
            } else {
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{at}: {v}");
            }
        }
    }
}

/// The cfg's VIEW checks to TLC's verdict, counts and trace on every backend: TLC's counts
/// from specs/regress/manifest.json, and ViewViolation's trace from
/// results/tlc/regress/view_violation-w1.log, which dedupes by the view (hist differs)
#[test]
fn view_specs_match_tlc_on_every_backend() {
    let ok = [
        ("ViewHistory", (4, 7, 4)),
        ("ViewTuple", (12, 25, 7)),
        ("ViewRecord", (27, 106, 7)),
        ("ViewInitCollapse", (4, 12, 2)),
    ];
    for (backend, flags) in view_backends() {
        for (name, tlc) in ok {
            let tla = format!("specs/regress/{name}.tla");
            let cfg = format!("specs/regress/{name}.cfg");
            let out = run(&[&["check", &tla, &cfg, "--json"][..], &flags].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {name}: {v}");
            assert_eq!(counts(&v), tlc, "{backend} {name}: {v}");
        }

        let out = run(&[
            &[
                "check",
                "specs/regress/ViewViolation.tla",
                "specs/regress/ViewViolation.cfg",
                "--json",
            ][..],
            &flags,
        ]
        .concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let steps: Vec<(String, String, String, String)> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("{backend}: a trace in {v}"))
            .iter()
            .map(|s| {
                let t = &s["tla"];
                let f = |k: &str| t[k].as_str().expect("a TLA+ value").to_string();
                (
                    s["action"].as_str().expect("an action").to_string(),
                    f("x"),
                    f("y"),
                    f("hist"),
                )
            })
            .collect();
        let want = [
            ("Initial predicate", "0", "0", "<<>>"),
            ("IncX", "1", "0", "<<\"x\">>"),
            ("IncX", "2", "0", "<<\"x\", \"x\">>"),
            ("IncY", "2", "1", "<<\"x\", \"x\", \"y\">>"),
        ]
        .map(|(a, x, y, h)| (a.into(), x.into(), y.into(), h.into()));
        assert_eq!(steps, want, "{backend}: {v}");

        // an error evaluating the view stops where TLC does, after Init or on a successor; an
        // invariant an initial state before the failing view violates comes first. Forced --gpu
        // declines cleanly without a wrong verdict because GPU records omit VIEW fault sites
        for (cfg, code, kind) in [
            ("ViewEvalErrorInit", 75, Some("view_evaluation")),
            ("ViewEvalError", 75, Some("next_evaluation")),
            ("ViewEvalErrorInitInv", 12, None),
        ] {
            let cfg_path = format!("specs/regress/{cfg}.cfg");
            let out = run(&[
                &[
                    "check",
                    "specs/regress/ViewEvalError.tla",
                    &cfg_path,
                    "--json",
                ][..],
                &flags,
            ]
            .concat());
            let v = json(&out);
            if backend == "metal" {
                assert_eq!(out.status.code(), Some(1), "{backend} {cfg}: {v}");
                assert_eq!(v["result"], "stopped", "{backend} {cfg}: {v}");
                assert!(v["violation"].is_null(), "{backend} {cfg}: {v}");
                assert!(v["stats"].is_null(), "{backend} {cfg}: {v}");
            } else {
                assert_eq!(out.status.code(), Some(code), "{backend} {cfg}: {v}");
                if let Some(kind) = kind {
                    assert_eq!(v["error"]["kind"], kind, "{backend} {cfg}: {v}");
                }
                if cfg == "ViewEvalError" {
                    assert_eq!(v["error"]["action"], "Next", "{backend}: {v}");
                    let xs: Vec<&str> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("{backend}: a trace in {v}"))
                        .iter()
                        .map(|s| s["tla"]["x"].as_str().expect("a TLA+ value"))
                        .collect();
                    assert_eq!(xs, ["0", "1", "2", "3"], "{backend}: {v}");
                }
            }
        }

        // Init's 41 states with a view stop the run before Next, which would break Inv
        let out = run(&[
            &["check", "tests/specs/ViewInitGrow.tla", "--json"][..],
            &flags,
        ]
        .concat());
        let v = json(&out);
        if backend == "metal" {
            assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            assert!(v["violation"].is_null(), "{backend}: {v}");
            assert!(v["stats"].is_null(), "{backend}: {v}");
        } else {
            assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "view_evaluation", "{backend}: {v}");
            assert_eq!(counts(&v), (41, 42, 1), "{backend}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], "41", "{backend}: {v}");
        }
    }

    // default auto mode falls back cleanly from the GPU and matches TLC on all four VIEW
    // evaluation-error cases
    for (cfg, code, kind) in [
        ("ViewEvalErrorInit", 75, Some("view_evaluation")),
        ("ViewEvalError", 75, Some("next_evaluation")),
        ("ViewEvalErrorInitInv", 12, None),
    ] {
        let cfg_path = format!("specs/regress/{cfg}.cfg");
        let out = run(&[
            "check",
            "specs/regress/ViewEvalError.tla",
            &cfg_path,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "auto {cfg}: {v}");
        if let Some(kind) = kind {
            assert_eq!(v["error"]["kind"], kind, "auto {cfg}: {v}");
        }
        if cfg == "ViewEvalError" {
            assert_eq!(v["error"]["action"], "Next", "auto: {v}");
            let xs: Vec<&str> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("auto: a trace in {v}"))
                .iter()
                .map(|s| s["tla"]["x"].as_str().expect("a TLA+ value"))
                .collect();
            assert_eq!(xs, ["0", "1", "2", "3"], "auto: {v}");
        }
    }
    let out = run(&["check", "tests/specs/ViewInitGrow.tla", "--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(75), "auto ViewInitGrow: {v}");
    assert_eq!(
        v["error"]["kind"], "view_evaluation",
        "auto ViewInitGrow: {v}"
    );
}

#[test]
fn view_collapses_states_with_one_view() {
    for backend in harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/Countdown.tla",
            "tests/specs/CountdownView.cfg",
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        assert_eq!(out.status.code(), Some(0));
        let v = json(&out);
        assert_eq!(v["result"], "ok");
        let stats = &v["stats"];
        assert_eq!(
            (&stats["distinct"], &stats["generated"], &stats["depth"]),
            (
                &serde_json::json!(2),
                &serde_json::json!(3),
                &serde_json::json!(2)
            )
        );
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
    // a cold check on the default backend runs the VIEW on the tier-0 interpreter, with
    // TLC's counts
    let v = json(
        &tier0(&[
            "check",
            "tests/specs/Countdown.tla",
            "tests/specs/CountdownView.cfg",
            "--cpu",
            "--json",
        ])
        // a cached JIT image would make the check warm
        .env("WARPSPEC_CODE_CACHE_MAX", "0")
        // a bounded probe with a long head start answers before the compiled search begins
        .env("WARPSPEC_TIER0_RACE", "off")
        .env("WARPSPEC_TIER0_MAX_MS", "60000")
        .output()
        .expect("run warpspec"),
    );
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(counts(&v), (2, 3, 2), "{v}");

    // a compact run checks invariants before it drops views it has seen, so it is refused
    for backend in harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/Countdown.tla",
            "tests/specs/CountdownView.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--compact",
            "1024",
        ]);
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let all = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            all.contains("--compact under the cfg's VIEW is not supported"),
            "{all}"
        );
    }

    // --dfid keeps a state per view in an order TLC randomizes, and a compiled walk could not
    // start from every initial state
    for (mode, kind, why) in [
        (
            &["--dfid", "5"][..],
            "runner",
            "--dfid under the cfg's VIEW merged distinct states",
        ),
        (
            &["--simulate"],
            "generation",
            "compiled walks require safety checks and a complete initial vector without VIEW",
        ),
    ] {
        for backend in harness::active_backends(&["jit", "rustc"]) {
            let out = run(&[
                &[
                    "check",
                    "tests/specs/Countdown.tla",
                    "tests/specs/CountdownView.cfg",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ][..],
                mode,
            ]
            .concat());
            let v = json(&out);
            assert_stopped(&format!("{mode:?} {backend}"), &out, &v, (kind, why));
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{mode:?} {backend}: {v}"
            );
        }
    }

    // --continue finds what TLC's -continue does, and stops at a view's evaluation error as it
    // does
    for (backend, spec, cfg, code, tlc) in harness::active_rows(
        [
            (
                "rustc",
                "tests/specs/Countdown",
                "tests/specs/CountdownView",
                0,
                Some((2, 3, 2)),
            ),
            (
                "jit",
                "tests/specs/Countdown",
                "tests/specs/CountdownView",
                0,
                Some((2, 3, 2)),
            ),
            (
                "jit",
                "specs/regress/ViewHistory",
                "specs/regress/ViewHistory",
                0,
                Some((4, 7, 4)),
            ),
            (
                "jit",
                "specs/regress/ViewEvalError",
                "specs/regress/ViewEvalError",
                75,
                None,
            ),
            (
                AUTO_COLD,
                "specs/regress/ViewEvalError",
                "specs/regress/ViewEvalErrorInit",
                75,
                None,
            ),
        ],
        |row| row.0,
    ) {
        let out = run(&[
            "check",
            &format!("{spec}.tla"),
            &format!("{cfg}.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{backend} {cfg}: {v}");
        if let Some(tlc) = tlc {
            assert_eq!(counts(&v), tlc, "{backend} {cfg}: {v}");
        }
    }
    // the compiled searches leave a view that fails on an initial state to the interpreter
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "specs/regress/ViewEvalError.tla",
            "specs/regress/ViewEvalErrorInit.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--json",
        ]);
        let v = json(&out);
        let why = "unsupported initial VIEW failure";
        assert_stopped(backend, &out, &v, ("runner", why));
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
    }

    // --coverage runs under a VIEW on each compiled search, which tier 0 leaves it to, and lists
    // what TLC 2026.12.01 lists for it
    for backend in harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/Countdown.tla",
            "tests/specs/CountdownView.cfg",
            "--cpu",
            "--coverage",
            "--cpu-backend",
            backend,
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        for row in [
            "  <Init line 11, col 1 to line 11, col 4 of module Countdown>: 1:1\n",
            "  <Next line 13, col 1 to line 13, col 4 of module Countdown>: 1:2\n",
        ] {
            assert!(text.contains(row), "{text}");
        }
    }
}

#[test]
fn missing_gpu_gives_a_setup_hint() {
    let gpu = if cfg!(all(target_os = "macos", feature = "metal")) {
        "metal"
    } else {
        "cuda"
    };
    let out = warpspec(&["check", "tests/specs/Jugs.tla", "--gpu", "--json"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "gpu_unavailable");
    assert_eq!(
        v["error"]["hint"], "unset WARPSPEC_NO_GPU (it keeps every check off the GPU)",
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
    let out = warpspec(&["check", "tests/specs/Jugs.tla", "--json", "--no-trace"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(12));
    let v = json(&out);
    assert_eq!(v["backend"], "cpu");
    let off = &v["gpu_ineligible"];
    assert_eq!(off["backend"], gpu, "{v}");
    assert_eq!(off["outcome"], "cpu_fallback", "{v}");
    assert_eq!(
        off["blockers"][0]["subject"]["name"], "WARPSPEC_NO_GPU",
        "{v}"
    );

    // the human report gives the same reason in one note, with no setup hint
    let out = warpspec(&["check", "tests/specs/Jugs.tla", "--no-trace"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(12));
    let err = String::from_utf8_lossy(&out.stderr);
    let notes: Vec<&str> = err.lines().filter(|l| l.starts_with("note:")).collect();
    assert_eq!(notes.len(), 1, "{err}");
    assert!(
        notes[0].contains("(WARPSPEC_NO_GPU is set)") && !err.contains("unset WARPSPEC_NO_GPU"),
        "{err}"
    );

    // and --gpu names the reason and its hint once
    let out = warpspec(&["check", "tests/specs/Jugs.tla", "--gpu"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let all = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(all.matches("WARPSPEC_NO_GPU is set").count(), 1, "{all}");
    assert_eq!(
        all.matches("unset WARPSPEC_NO_GPU (it keeps every check off the GPU)")
            .count(),
        1,
        "{all}"
    );
}

/// A one-word model whose sequence of a one-value type may grow past the 65,536 elements the
/// trace decoder takes, so Metal searches it but cannot decode its states; it reaches
/// `<<0, 0>>`, which violates Inv
#[cfg(all(target_os = "macos", feature = "metal"))]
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
    let out = warpspec(&["check", "tests/specs/Jugs.tla", "--gpu", "--json"])
        .env("WARPSPEC_CUDA_BACKEND", "clang")
        .env("WARPSPEC_ARCH", "sm_120")
        // WARPSPEC_NO_GPU, set for the runs that must stay on the CPU, would stop it first
        .env_remove("WARPSPEC_NO_GPU")
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "usage", "{v}");
    assert_eq!(
        v["error"]["message"], "WARPSPEC_CUDA_BACKEND: \"clang\" is neither nvrtc nor ptx",
        "{v}"
    );
}

/// The model a check of the spec and cfg `spec` runs on CUDA
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn cuda_model(spec: &[&str; 2], int_bits: Option<u32>) -> warpspec_cuda::Model {
    let name = Path::new(spec[0]).file_stem().and_then(|n| n.to_str());
    cuda_model_of(
        name.expect("a module name"),
        &source(spec[0]),
        &source(spec[1]),
        int_bits,
    )
}

/// [`cuda_model`] of the module `name`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn cuda_model_of(name: &str, tla: &str, cfg: &str, int_bits: Option<u32>) -> warpspec_cuda::Model {
    use cuda_fixture::{device, pipeline::Fixture};
    use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget};

    let options = CompileOptions {
        int_bits,
        ..Default::default()
    };
    let package = Fixture::load(name, tla, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(CompileRequest::verdict(CompileTarget::Gpu), options)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    device::cuda::model(&package).unwrap_or_else(|e| panic!("{name}: {e:?}"))
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
const JUGS: [&str; 2] = ["tests/specs/Jugs.tla", "tests/specs/Jugs.cfg"];

/// The kernel directories a check keeps under the cache at `dir`: direct PTX's and NVRTC's
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn kernel_dirs(dir: &Path) -> [warpspec_cuda::CacheDir; 2] {
    ["v1/ptx", "v1/cuda"].map(|rel| warpspec_cuda::CacheDir::under(dir, rel))
}

/// Asserts that PTX defines each kernel of `names`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn has_kernels(ptx: &str, names: &[&str]) {
    for k in names {
        assert!(ptx.contains(&format!(".entry {k}(")), "{k} is missing");
    }
}

/// A `--gpu --build-only` check for sm_120 on the default CUDA backend (a test sets
/// `WARPSPEC_CUDA_BACKEND` for another): no GPU probe, nothing downloaded unless a test allows
/// it, and a fresh cache
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_check(cache: &Path, extra: &[&str]) -> Command {
    nvrtc_check_of(&["tests/specs/Jugs.tla"], cache, extra)
}

/// [`nvrtc_check`] of the spec (and cfg) `spec`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_check_of(spec: &[&str], cache: &Path, extra: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.env("WARPSPEC_TIER0", "off");
    cmd.arg("check")
        .args(spec)
        .args(["--gpu", "--build-only"])
        .args(extra)
        .arg("--cache-dir")
        .arg(cache)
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
    let hint = b["hint"].as_str().expect("a hint");
    assert!(hint.starts_with("point WARPSPEC_NVRTC at an NVRTC"), "{v}");
    assert!(!hint.contains("WARPSPEC_INSTALL_NVRTC"), "{v}");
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
/// whose state is two words wide takes the same path
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn the_default_cuda_backend_writes_ptx_and_fetches_nothing() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let wide = tempfile::tempdir().expect("a temporary directory");
    let (tla, cfg) = (
        wide.path().join("WideFn.tla"),
        wide.path().join("WideFn.cfg"),
    );
    std::fs::write(&tla, WIDE).expect("write the spec");
    std::fs::write(&cfg, WIDE_CFG).expect("write the cfg");
    let wide = [&tla, &cfg].map(|path| path.to_str().expect("utf-8"));
    for spec in [&["tests/specs/Jugs.tla"][..], &wide[..]] {
        let out = nvrtc_check_of(spec, cache.path(), &["--json"])
            .env_remove("WARPSPEC_NVRTC")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{spec:?}: {v}");
        assert_eq!(v["result"], "built", "{v}");
        assert_eq!(
            Path::new(v["cache"]["dir"].as_str().expect("a dir")),
            cache.path().join("v1/ptx"),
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
    assert!(!cache.path().join("v1/cuda").exists());
    assert!(!cache.path().join("nvrtc").exists());
}

/// Whether an NVRTC is installed on this machine, which leaves a check nothing to download
#[cfg(target_os = "linux")]
fn nvrtc_here() -> bool {
    warpspec_cuda::nvrtc::Nvrtc::load().is_ok_and(|n| {
        let source = n.source.name();
        eprintln!("skipped: this machine has NVRTC at {} ({source})", n.path);
        true
    })
}

/// The PATH whose `curl` is the shell script `body`, kept in `bin`
#[cfg(target_os = "linux")]
fn with_curl(bin: &Path, body: &str) -> std::ffi::OsString {
    use std::os::unix::fs::PermissionsExt;

    let curl = bin.join("curl");
    std::fs::write(&curl, format!("#!/bin/sh\n{body}")).expect("write the fake curl");
    std::fs::set_permissions(&curl, std::fs::Permissions::from_mode(0o755))
        .expect("make the fake curl executable");
    let path = std::env::var_os("PATH").unwrap_or_default();
    std::env::join_paths(std::iter::once(bin.to_path_buf()).chain(std::env::split_paths(&path)))
        .expect("a PATH")
}

/// A model only NVRTC could compile for downloads none without the user's consent, and the
/// refusal says how to give it. `WARPSPEC_INSTALL_NVRTC` gives it as `--install-nvrtc` does
#[test]
#[cfg(target_os = "linux")]
fn nothing_downloads_an_nvrtc_without_consent() {
    if nvrtc_here() {
        return;
    }
    let bin = tempfile::tempdir().expect("a temporary directory");
    let ran = bin.path().join("ran");
    let path = with_curl(bin.path(), &format!("touch '{}'\nexit 7\n", ran.display()));
    let cache = tempfile::tempdir().expect("a temporary directory");
    for (consent, asks) in [(None, false), (Some("0"), false), (Some("1"), true)] {
        let mut check = nvrtc_check(cache.path(), &["--json"]);
        check
            .env_remove("WARPSPEC_NVRTC")
            .env("WARPSPEC_ARCH", "sm_61")
            .env("PATH", &path);
        if let Some(consent) = consent {
            check.env("WARPSPEC_INSTALL_NVRTC", consent);
        }
        let out = check.output().expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{consent:?}: {v}");
        assert_eq!(v["error"]["kind"], "gpu_unavailable", "{consent:?}: {v}");
        assert_eq!(ran.exists(), asks, "{consent:?}: {v}");
        if !asks {
            let hint = v["error"]["hint"].as_str().expect("a hint");
            assert!(
                hint.starts_with("pass --install-nvrtc (or set WARPSPEC_INSTALL_NVRTC=1)"),
                "{v}"
            );
        }
    }
    let installs = cache.path().join("nvrtc");
    assert_eq!(files_under(&installs), [installs.join("install.lock")]);
}

/// A download whose SHA-256 is not the pinned one is refused before anything reads it, and no
/// file of it stays in the cache
#[test]
#[cfg(target_os = "linux")]
fn an_nvrtc_download_with_another_hash_leaves_no_file() {
    if nvrtc_here() {
        return;
    }
    let bin = tempfile::tempdir().expect("a temporary directory");
    let ran = bin.path().join("ran");
    let path = with_curl(
        bin.path(),
        &format!(
            "touch '{}'\n\
             while [ $# -gt 0 ]; do\n\
             if [ \"$1\" = -o ]; then printf 'not the archive' > \"$2\"; fi\n\
             shift\n\
             done\n\
             printf 200\n",
            ran.display()
        ),
    );
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json", "--install-nvrtc"])
        .env_remove("WARPSPEC_NVRTC")
        .env("WARPSPEC_ARCH", "sm_61")
        .env("PATH", &path)
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    let reason = v["gpu_ineligible"]["blockers"][0]["reason"]
        .as_str()
        .expect("a reason");
    assert!(
        reason.starts_with("could not install NVRTC")
            && reason.contains("has SHA-256")
            && reason.contains("nothing was installed"),
        "{v}"
    );
    assert!(ran.exists(), "the download ran");
    let installs = cache.path().join("nvrtc");
    assert_eq!(files_under(&installs), [installs.join("install.lock")]);
}

/// A download `--install-nvrtc` asks for that fails (here a `curl` that cannot connect), for a
/// model the direct PTX emitter refuses (an arch older than sm_70), is named among the
/// check's blockers, ahead of the refusal. Linux only, where warpspec pins a download and the
/// fake `curl` runs. Skipped where an NVRTC is installed
#[test]
#[cfg(target_os = "linux")]
fn a_failed_nvrtc_download_is_named_where_direct_ptx_refuses() {
    if nvrtc_here() {
        return;
    }
    let bin = tempfile::tempdir().expect("a temporary directory");
    let path = with_curl(
        bin.path(),
        "echo 'curl: (7) Failed to connect' >&2\nexit 7\n",
    );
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

/// A model whose one variable packs into 85 bits, so its state is two words wide
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const WIDE: &str = r"---- MODULE WideFn ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..5 |-> 0]
Next == \E i \in 1..5 : f[i] < 60000 /\ f' = [f EXCEPT ![i] = @ + 30000]
TypeOK == \A i \in 1..5 : f[i] \in {0, 30000, 60000}
====
";
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const WIDE_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// The direct PTX emitter names an arch older than sm_70 it does not write for, keeping
/// nothing
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_names_an_old_arch_and_keeps_nothing() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let [ptx, _] = kernel_dirs(cache.path());
    let model = cuda_model(&JUGS, None);
    let err = compile_direct_error(&model, "sm_61", &ptx);
    assert_eq!(
        err.to_string(),
        "the direct PTX backend targets sm_70 and newer, not sm_61"
    );
    assert!(!cache.path().join("v1/ptx").exists());
}

/// NVRTC compiles the model `direct_ptx_names_an_old_arch_and_keeps_nothing` refuses, or names
/// the targets it has
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_compiles_what_direct_ptx_refuses_or_names_its_archs() {
    use warpspec_cuda::{CompileError, compile, nvrtc::Nvrtc};

    let cache = tempfile::tempdir().expect("a temporary directory");
    let [_, cuda] = kernel_dirs(cache.path());
    let nvrtc = Nvrtc::load().expect("NVRTC");
    match compile(&nvrtc, &cuda_model(&JUGS, None), "sm_61", Some(&cuda)) {
        Ok(kernels) => has_kernels(kernels.ptx().expect("the PTX"), &SEARCH_KERNELS),
        Err(CompileError::UnsupportedArch {
            arch, supported, ..
        }) => {
            assert_eq!(arch, "sm_61");
            assert!(!supported.contains(&61), "{supported:?}");
        }
        Err(e) => panic!("{e}"),
    }
}

/// The refusal of the direct PTX search kernels of `model` for `arch`
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn compile_direct_error(
    model: &warpspec_cuda::Model,
    arch: &str,
    cache: &warpspec_cuda::CacheDir,
) -> warpspec_cuda::CompileError {
    match warpspec_cuda::compile::compile_direct(model, arch, Some(cache)) {
        Ok(_) => panic!("direct PTX wrote kernels for {arch}"),
        Err(e) => e,
    }
}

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
            cache.path().join("v1/cuda"),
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
    let ptx = cache.path().join("v1/ptx");
    assert!(
        !ptx.exists() || std::fs::read_dir(&ptx).expect("ptx/").next().is_none(),
        "{v}"
    );
}

/// Kernels every search module defines
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const SEARCH_KERNELS: [&str; 6] = [
    "ws_seed",
    "ws_expand",
    "ws_check",
    "ws_filter",
    "ws_vinsert",
    "ws_fingerprints",
];

/// `WARPSPEC_CUDA_BACKEND=ptx` on a GPU older than sm_70 refuses the model with advice the
/// check can follow: NVRTC compiles for it only once that setting is unset, so the hint says
/// that before naming any download
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_alone_on_an_old_gpu_says_to_unset_the_backend() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json", "--install-nvrtc"])
        .env("WARPSPEC_CUDA_BACKEND", "ptx")
        .env("WARPSPEC_ARCH", "sm_61")
        .env_remove("WARPSPEC_NVRTC")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    let blockers = v["gpu_ineligible"]["blockers"]
        .as_array()
        .expect("blockers");
    assert_eq!(blockers.len(), 1, "{v}");
    let b = &blockers[0];
    assert_eq!(
        b["reason"], "the direct PTX backend targets sm_70 and newer, not sm_61",
        "{v}"
    );
    let hint = b["hint"].as_str().expect("a hint");
    assert!(
        hint.starts_with("unset WARPSPEC_CUDA_BACKEND (or set it to nvrtc)"),
        "{v}"
    );
    assert!(
        hint.ends_with("or set WARPSPEC_ARCH if the GPU is not sm_61"),
        "{v}"
    );
    // the flag never downloads where the backend cannot use NVRTC
    assert!(!cache.path().join("nvrtc").exists());
}

/// `WARPSPEC_CUDA_BACKEND=ptx` for a GPU older than sm_70 is refused by the arch, for the
/// search's kernels and the simulation's, and installs nothing
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_alone_on_an_old_gpu_names_the_arch() {
    use warpspec_cuda::{CompileError, Program, StepRule, compile::compile_direct_program};

    let model = cuda_model(&JUGS, None);
    for program in [Program::Search, Program::Simulate(StepRule::Successor)] {
        for arch in ["sm_61", "sm_52"] {
            match compile_direct_program(&model, program, arch, None) {
                Err(CompileError::ArchTooOld { arch: named }) => assert_eq!(named, arch),
                Err(e) => panic!("{arch}: {e}"),
                Ok(_) => panic!("direct PTX wrote kernels for {arch}"),
            }
        }
    }
}

/// A liveness check on a GPU older than sm_70 offers no NVRTC download and no backend change:
/// CUDA runs the liveness pass only with the direct PTX backend's kernels, so `--install-nvrtc`
/// downloads nothing and no hint names it
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn a_liveness_check_on_an_old_gpu_offers_no_nvrtc() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check_of(
        &[
            "tests/specs/tier0_liveness/Cycle.tla",
            "tests/specs/tier0_liveness/CycleOften.cfg",
        ],
        cache.path(),
        &["--json", "--install-nvrtc"],
    )
    .env("WARPSPEC_ARCH", "sm_61")
    .env_remove("WARPSPEC_NVRTC")
    .env_remove("WARPSPEC_CUDA_BACKEND")
    .output()
    .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    let blockers = v["gpu_ineligible"]["blockers"]
        .as_array()
        .expect("blockers");
    assert_eq!(
        blockers[0]["reason"], "the direct PTX backend targets sm_70 and newer, not sm_61",
        "{v}"
    );
    assert_eq!(
        blockers[0]["hint"],
        "check on the CPU, as CUDA runs the liveness pass only with the direct PTX backend's kernels, which no NVRTC replaces; or set WARPSPEC_ARCH if the GPU is not sm_61",
        "{v}"
    );
    // WARPSPEC_CUDA_BACKEND is unset and direct PTX has refused, so only skipping helps
    assert_eq!(blockers.len(), 2, "{v}");
    assert_eq!(blockers[1]["kind"], "liveness", "{v}");
    assert_eq!(
        blockers[1]["hint"],
        "rerun with --skip-liveness to check safety on the GPU, leaving the liveness PROPERTIES unchecked",
        "{v}"
    );
    assert!(!cache.path().join("nvrtc").exists());
}

/// The liveness pass has direct PTX's kernels alone, which no NVRTC replaces: they are written
/// for sm_70 and newer, and an older GPU is refused by its arch with nothing installed
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_writes_the_liveness_pass_for_sm_70_and_newer() {
    use warpspec_cuda::{CompileError, live::compile_direct_live};

    let cache = tempfile::tempdir().expect("a temporary directory");
    let [ptx, _] = kernel_dirs(cache.path());
    let model = cuda_model(
        &[
            "tests/specs/tier0_liveness/Cycle.tla",
            "tests/specs/tier0_liveness/CycleOften.cfg",
        ],
        None,
    );
    match compile_direct_live(&model, "sm_61", Some(&ptx)) {
        Err(CompileError::ArchTooOld { arch }) => assert_eq!(arch, "sm_61"),
        Err(e) => panic!("{e}"),
        Ok(_) => panic!("direct PTX wrote kernels for sm_61"),
    }
    assert!(!cache.path().join("v1/ptx").exists());
    let kernels = compile_direct_live(&model, "sm_70", Some(&ptx)).expect("the kernels");
    assert!(kernels.ptx().contains(".target sm_70"));
}

/// Direct PTX writes a model whose variable spans both words of its state, loading and storing
/// each, on every platform, Windows too, whose NVRTC has no 128-bit integers
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_writes_a_128_bit_model() {
    let model = cuda_model_of("WideFn", WIDE, WIDE_CFG, None);
    assert_eq!(model.meta().words, 2);
    let kernels =
        warpspec_cuda::compile::compile_direct(&model, "sm_89", None).expect("the kernels");
    let text = kernels.ptx().expect("the PTX");
    has_kernels(text, &SEARCH_KERNELS);
    assert!(text.contains(".target sm_89"), "{text:.300}");
    // the second word sits eight bytes past the first
    assert!(
        text.contains("+8]") && text.contains("ld.global.") && text.contains("st.global."),
        "{text:.300}"
    );
}

/// The simulation's kernels are written as PTX too, so a GPU simulation needs no NVRTC, and
/// they are keyed apart from the search's
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_writes_the_simulation_without_nvrtc() {
    use warpspec_cuda::{Program, StepRule, compile::compile_direct_program};

    let cache = tempfile::tempdir().expect("a temporary directory");
    let [ptx, _] = kernel_dirs(cache.path());
    let model = cuda_model(&JUGS, None);
    let build = |program| {
        compile_direct_program(&model, program, "sm_89", Some(&ptx)).expect("the kernels")
    };
    let walks = Program::Simulate(StepRule::Successor);
    let simulate = build(walks);
    assert!(!simulate.cached());
    let text = simulate.ptx().expect("the PTX");
    has_kernels(
        text,
        &[
            "ws_sim_init",
            "ws_sim_start",
            "ws_sim_walk",
            "ws_sim_replay",
        ],
    );
    assert!(
        !text.contains(".entry ws_expand("),
        "only the simulation's kernels"
    );
    let search = build(Program::Search);
    assert!(!search.cached());
    assert_ne!(search.key(), simulate.key());
    let again = build(walks);
    assert!(again.cached());
    assert_eq!(again.key(), simulate.key());
    assert_eq!(again.ptx(), simulate.ptx());
    assert!(!cache.path().join("v1/cuda").exists());
}

/// Direct PTX's kernels are cached under `ptx/`, apart from NVRTC's `cuda/`, and a second PTX
/// build reads its PTX back, keyed by the model, so it emits nothing
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn direct_ptx_kernels_cache_apart_from_nvrtc() {
    use warpspec_cuda::compile::compile_direct;

    let cache = tempfile::tempdir().expect("a temporary directory");
    let [ptx, _] = kernel_dirs(cache.path());
    let model = cuda_model(&JUGS, None);
    let build = || compile_direct(&model, "sm_89", Some(&ptx)).expect("the kernels");
    let cold = build();
    assert!(!cold.cached() && cold.cache_written());
    let file = ptx.path().join(format!("{}.ptx", cold.key()));
    let text = std::fs::read_to_string(&file).expect("the PTX");
    assert!(text.contains(".target sm_89"), "{text:.200}");
    has_kernels(&text, &SEARCH_KERNELS);
    assert!(!cache.path().join("v1/cuda").exists());
    let warm = build();
    assert!(warm.cached() && !warm.cache_written());
    assert_eq!(warm.key(), cold.key());
    assert_eq!(warm.ptx(), cold.ptx());
    // another model's kernels under this key are not this model's
    std::fs::write(&file, text.replace("ws_expand", "ws_other")).expect("damage the PTX");
    let damaged = build();
    assert!(!damaged.cached());
    assert_eq!(damaged.ptx(), cold.ptx());
}

/// NVRTC keys and stores its own build of a model that direct PTX has already built
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_kernels_cache_apart_from_direct_ptx() {
    use warpspec_cuda::compile::{compile, compile_direct};

    let cache = tempfile::tempdir().expect("a temporary directory");
    let [ptx, cuda] = kernel_dirs(cache.path());
    let model = cuda_model(&JUGS, None);
    let direct = compile_direct(&model, "sm_89", Some(&ptx)).expect("the kernels");
    let nvrtc = warpspec_cuda::nvrtc::Nvrtc::load().expect("NVRTC");
    let other = compile(&nvrtc, &model, "sm_89", Some(&cuda)).expect("the kernels");
    assert!(!other.cached());
    assert_ne!(other.key(), direct.key());
    assert!(cuda.path().join(format!("{}.ptx", other.key())).exists());
}

/// `warpspec check --install-nvrtc` against NVIDIA's server, on a machine with no NVRTC: the
/// pinned archive downloads, matches its SHA-256 and unpacks NVRTC beside its builtins in the
/// cache, and the check compiles the model's kernels with that copy, which is on no loader
/// path. Needs the network, so run it by name:
/// `cargo test -p warpspec --test check -- --ignored installs_nvidia_s_nvrtc`
#[test]
#[ignore = "downloads about 75-115 MB from NVIDIA"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn installs_nvidia_s_nvrtc_and_compiles_with_it() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = nvrtc_check(cache.path(), &["--json", "--install-nvrtc"])
        .env("WARPSPEC_CUDA_BACKEND", "nvrtc")
        .env_remove("WARPSPEC_NVRTC")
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
    // NVRTC and its builtins land side by side under the cache's nvrtc/ directory, unless
    // discovery found an NVRTC that compiles for sm_120, which leaves nothing to download
    let installed = cache.path().join("nvrtc");
    if !installed.exists() {
        eprintln!("skipped: an NVRTC on this machine compiles for sm_120, so nothing downloaded");
        return;
    }
    let mut files = Vec::new();
    let mut dirs = vec![installed.clone()];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).expect("the installed NVRTC") {
            let e = e.expect("an entry");
            if e.file_type().expect("a type").is_dir() {
                dirs.push(e.path());
            } else {
                files.push(e.path());
            }
        }
    }
    let named = |prefix: &str| {
        files.iter().find(|f| {
            f.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.to_ascii_lowercase().starts_with(prefix))
        })
    };
    let library = named("libnvrtc.so")
        .or_else(|| named("nvrtc64"))
        .unwrap_or_else(|| panic!("no NVRTC library under {}: {files:?}", installed.display()));
    let builtins = named("libnvrtc-builtins")
        .or_else(|| named("nvrtc-builtins64"))
        .unwrap_or_else(|| panic!("no builtins under {}: {files:?}", installed.display()));
    assert_eq!(library.parent(), builtins.parent(), "{files:?}");
}

/// `--build-only` for an arch, on a machine with NVRTC and no GPU: the model compiles in this
/// process, with no runner built, and a second check of it loads the kernels from the cache
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_builds_kernels_ahead_without_a_gpu() {
    let nvrtc = warpspec_cuda::nvrtc::Nvrtc::load().expect("NVRTC");
    // the newest target this NVRTC has, so the test runs with whichever toolkit is installed
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    let arch = format!("sm_{}", archs.last().expect("a target"));
    let cache = tempfile::tempdir().expect("a temporary directory");
    let build = || {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_TIER0", "off")
            .args([
                "check",
                "tests/specs/Jugs.tla",
                "--gpu",
                "--build-only",
                "--json",
            ])
            .arg("--cache-dir")
            .arg(cache.path())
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
    let kernels = cache.path().join("v1/cuda");
    assert_eq!(
        Path::new(cold["cache"]["dir"].as_str().expect("a dir")),
        kernels
    );
    let cubin = std::fs::read(kernels.join(format!("{key}.cubin"))).expect("the CUBIN");
    assert_eq!(&cubin[..12], b"WSCUBIN1\x7fELF");
    let ptx = std::fs::read_to_string(kernels.join(format!("{key}.ptx"))).expect("the PTX");
    for k in [
        "ws_seed",
        "ws_expand",
        "ws_check",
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
    assert!(!cache.path().join("v1/models").exists());
    assert!(!cache.path().join("v1/target").exists());

    let warm = build();
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["key"], key, "{warm}");
}

/// A target the installed NVRTC does not compile for is refused with the toolkit and the
/// targets it has named, not as a fault in the model's lowering
#[test]
#[ignore = "needs NVRTC: run with --ignored where it is installed"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn nvrtc_names_a_target_it_does_not_support() {
    let nvrtc = warpspec_cuda::nvrtc::Nvrtc::load().expect("NVRTC");
    let err = match warpspec_cuda::compile(&nvrtc, &cuda_model(&JUGS, None), "sm_10", None) {
        Ok(_) => panic!("NVRTC compiled for sm_10"),
        Err(e) => e,
    };
    assert!(
        matches!(err, warpspec_cuda::CompileError::UnsupportedArch { .. }),
        "{err}"
    );
    let why = err.to_string();
    assert!(
        why.contains("does not compile for sm_10; it supports sm_"),
        "{why}"
    );
}

/// The GPU rebuilds the counterexample of a violation its exhaustive search finds, the one the
/// JIT prints, with no CPU runner and no cargo on PATH
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
#[cfg(target_os = "linux")]
fn a_cuda_violation_is_traced_without_cargo() {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_TIER0", "off")
        .args(["check", "tests/specs/Jugs.tla", "--gpu", "--json"])
        .arg("--cache-dir")
        .arg(cache.path())
        // cargo and rustup live under ~/.cargo/bin, which this PATH leaves out
        .env("PATH", "/usr/bin:/bin")
        .env_remove("WARPSPEC_CUDA_BACKEND")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_ARCH")
        .env_remove("WARPSPEC_INSTALL_NVRTC")
        .stdin(std::process::Stdio::null())
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["backend"], "gpu", "{v}");
    assert_eq!(v["violation"]["property"], "NotSolved", "{v}");
    assert!(v["cpu_backend"].is_null(), "{v}");
    let jit = [
        "check",
        "tests/specs/Jugs.tla",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ];
    let cpu = json(&run(&jit));
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(7), "{v}");
    assert_eq!(v["trace"], cpu["trace"], "{v}");
}

/// `warpspec check` of TracePruned with `backend`, and the exit code it gives
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn check_trace_pruned(backend: &str) -> (Option<i32>, Value) {
    let cache = tempfile::tempdir().expect("a temporary directory");
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_TIER0", "off")
        .args(["check", "specs/regress/TracePruned.tla", "--json", backend])
        .arg("--cache-dir")
        .arg(cache.path())
        .env_remove("WARPSPEC_NO_GPU")
        .env_remove("WARPSPEC_INSTALL_NVRTC")
        .stdin(std::process::Stdio::null())
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
const TRACE_PRUNED: [&str; 2] = [
    "specs/regress/TracePruned.tla",
    "specs/regress/TracePruned.cfg",
];

/// The kernels that check the states a CONSTRAINT prunes, and end a counterexample at one
#[cfg(not(all(target_os = "macos", feature = "metal")))]
const PRUNED_KERNELS: [&str; 4] = ["ws_expand", "ws_tr_eval", "ws_tr_count", "ws_tr_emit"];

/// A model that checks the states its CONSTRAINT prunes, as TLC does, builds for direct PTX
/// with the kernels that make those checks, and the CPU's trace ends at the pruned state
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn pruned_state_checks_build_for_the_gpu() {
    let model = cuda_model(&TRACE_PRUNED, None);
    let direct = warpspec_cuda::compile::compile_direct(&model, "sm_89", None).expect("PTX");
    has_kernels(direct.ptx().expect("the PTX"), &PRUNED_KERNELS);

    // TLC: Inv is violated at x = 4, a successor Small prunes
    let (code, cpu) = check_trace_pruned("--cpu");
    assert_eq!(code, Some(12), "{cpu}");
    assert_eq!(cpu["violation"]["property"], "Inv", "{cpu}");
    let trace = cpu["trace"].as_array().expect("a trace");
    assert_eq!(trace.len(), 3, "{cpu}");
    assert_eq!(trace[2]["pruned"], true, "{cpu}");
    assert_eq!(trace[2]["tla"]["r"], "[a |-> 4, b |-> \"hi\"]", "{cpu}");
}

/// NVRTC builds the same kernels as `pruned_state_checks_build_for_the_gpu`, and the search
/// finds TLC's violation with the CPU's trace, reconstructed on the GPU
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn pruned_state_checks_run_on_the_gpu() {
    let nvrtc = warpspec_cuda::nvrtc::Nvrtc::load().expect("NVRTC");
    let archs = nvrtc.supported_archs().expect("NVRTC lists its targets");
    let arch = format!("sm_{}", archs.last().expect("a target"));
    let model = cuda_model(&TRACE_PRUNED, None);
    let built = warpspec_cuda::compile(&nvrtc, &model, &arch, None).expect("kernels");
    has_kernels(built.ptx().expect("the PTX"), &PRUNED_KERNELS);

    let (_, cpu) = check_trace_pruned("--cpu");
    let (code, v) = check_trace_pruned("--gpu");
    assert_eq!(code, Some(12), "{v}");
    assert_eq!(v["backend"], "gpu", "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{v}");
    assert_eq!(v["trace"], cpu["trace"], "{v}");
    assert!(
        !v["notes"].to_string().contains("the CPU runner"),
        "the GPU traces it: {v}"
    );
}

#[cfg(not(all(target_os = "macos", feature = "metal")))]
#[path = "cuda_matrix/initial.rs"]
pub mod cuda_fixture;

#[cfg(all(target_os = "macos", feature = "metal"))]
#[allow(dead_code)]
#[path = "metal_matrix/fixture.rs"]
pub mod metal_fixture;

/// A forced GPU check without a device refuses, with no part of an answer
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn a_cuda_check_of_pruned_states_without_a_device_gives_no_answer() {
    for spec in [
        "specs/regress/SpillAllPruned.tla",
        "specs/regress/SpillFullPruned.tla",
    ] {
        let cache = tempfile::tempdir().unwrap();
        let out = warpspec(&["check", spec, "--gpu", "--json", "--cache-dir"])
            .arg(cache.path())
            .env("CUDA_VISIBLE_DEVICES", "")
            .output()
            .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["exit_code"], 1, "{v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "gpu_unavailable", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
        for field in [
            "stats",
            "backend",
            "violation",
            "trace",
            "lasso_trace",
            "simulation",
        ] {
            assert!(v[field].is_null(), "{field}: {v}");
        }
    }
}

/// A forced GPU check returns TLC's pruned initial violation
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn cuda_pruned_initial_cli_never_reports_success() {
    let spec = "specs/regress/SpillAllPruned.tla";
    let cache = tempfile::tempdir().unwrap();
    let out = warpspec(&["check", spec, "--gpu", "--json", "--cache-dir"])
        .arg(cache.path())
        .output()
        .unwrap();
    let gpu = json(&out);
    assert_eq!(out.status.code(), Some(12), "{gpu}");
    assert_eq!(gpu["exit_code"], 12, "{gpu}");
    assert!(gpu["stats"].is_null(), "{gpu}");
    assert_eq!(gpu["result"], "violation", "{gpu}");
    assert_eq!(gpu["backend"], "gpu", "{gpu}");
    assert_eq!(gpu["violation"]["property"], "Inv", "{gpu}");
    assert_eq!(gpu["trace"], pruned_initial_on_the_cpu()["trace"], "{gpu}");
}

/// A cold kernel write trims the cache even when the search ends at a pruned successor
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn cuda_pruned_successor_cli_trims_new_kernels() {
    let dir = tempfile::tempdir().unwrap();
    for (compiler, area) in [("ptx", "v1/ptx"), ("nvrtc", "v1/cuda")] {
        let out = warpspec(&[
            "check",
            "specs/regress/SpillFullPruned.tla",
            "--gpu",
            "--json",
            "--cache-dir",
        ])
        .arg(dir.path())
        .env("WARPSPEC_CUDA_BACKEND", compiler)
        .env("WARPSPEC_CACHE_MAX", "1")
        .output()
        .unwrap();
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["backend"], "gpu", "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), (64, 66, 2));
        assert_eq!(v["trace"][1]["pruned"], true, "{v}");
        assert_eq!(v["trace"][1]["vars"]["x"], 64, "{v}");
        assert_eq!(std::fs::read_dir(dir.path().join(area)).unwrap().count(), 0);
    }
}

/// The interpreter's report of SpillAllPruned, whose only initial state the constraint prunes
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn pruned_initial_on_the_cpu() -> Value {
    let spec = "specs/regress/SpillAllPruned.tla";
    let reference = run(&["check", spec, "--cpu", "--cpu-backend", "interp", "--json"]);
    let cpu = json(&reference);
    assert_eq!(reference.status.code(), Some(12), "{cpu}");
    assert_eq!(cpu["violation"]["property"], "Inv", "{cpu}");
    cpu
}

/// TLC fails on Init's only state even though the constraint leaves no state to expand
#[test]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn an_initial_state_the_constraint_prunes_fails_on_the_cpu() {
    let cpu = pruned_initial_on_the_cpu();
    assert_eq!(cpu["trace"].as_array().unwrap().len(), 1);
    assert_eq!(cpu["trace"][0]["pruned"], true);
    assert_eq!(cpu["trace"][0]["tla"]["x"], "1");
    assert!(cpu["stats"].is_null());
}

/// The CUDA kernels fail on the same state with the CPU's trace, in the plain, compact, spill
/// and simulation programs
#[test]
#[ignore = "needs an NVIDIA GPU: run through the GPU queue with --ignored"]
#[cfg(not(all(target_os = "macos", feature = "metal")))]
fn an_initial_state_the_constraint_prunes_fails_on_cuda() {
    use cuda_fixture::device::CudaCompiler;

    let cpu = pruned_initial_on_the_cpu();
    let dev = cuda_fixture::device();
    let spec = "specs/regress/SpillAllPruned.tla";
    let spill = tempfile::tempdir().expect("a spill directory");
    let spill = spill.path().to_str().expect("utf-8 path");
    for backend in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
        let rendered =
            cuda_fixture::initial(&dev, backend).unwrap_or_else(|e| panic!("{backend:?}: {e}"));
        assert_eq!(rendered["violation"]["name"], cpu["violation"]["property"]);
        assert_eq!(rendered["trace"], cpu["trace"], "{backend:?}");
        let compiler = match backend {
            CudaCompiler::DirectPtx => "ptx",
            CudaCompiler::Nvrtc => "nvrtc",
        };
        for extra in [
            &[][..],
            &["--compact", "1024"][..],
            &["--compact", "1024", "--spill", spill][..],
            &["--simulate"][..],
        ] {
            let out = warpspec(&[&["check", spec, "--gpu", "--json"][..], extra].concat())
                .env("WARPSPEC_CUDA_BACKEND", compiler)
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{compiler} {extra:?}: {v}");
            assert_eq!(v["backend"], "gpu", "{compiler} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["property"], "Inv",
                "{compiler} {extra:?}: {v}"
            );
            assert_eq!(v["trace"], cpu["trace"], "{compiler} {extra:?}: {v}");
        }
    }
}

/// The Metal backend: the model lowered to MSL and searched in-process, with no runner build
#[cfg(all(target_os = "macos", feature = "metal"))]
mod metal {
    use super::*;
    use metal_fixture::{compact_options, growing, options, package};
    use warpspec_abi::CapacityKind;
    use warpspec_gpu::LevelStop;
    use warpspec_lir::admission::Admitted;
    use warpspec_lir::{Dialect, RunnableGpu};
    use warpspec_metal::compact;

    /// How a compact search ended
    #[derive(Debug, PartialEq)]
    pub enum End {
        /// The distinct and generated states, and the depth
        Passes((u64, u64, u64)),
        /// The first invariant to fail in TLC's order, and the states of its trace
        Fails { name: String, trace: usize },
        /// A full buffer or set, which gives no verdict
        Full(CapacityKind),
    }

    /// Runs the compact search `opts` asks for, with the spill tier's report
    pub fn compact_end(art: &RunnableGpu, opts: &compact::Options) -> (End, Option<Value>) {
        let model = metal_fixture::model(art);
        let out = match compact::run(Admitted::check(&model).unwrap(), opts) {
            Ok(out) => out,
            Err(e) => match e.downcast_ref::<warpspec_gpu::Limit>() {
                Some(limit) => return (End::Full(limit.capacity_kind()), None),
                None => panic!("{e:#}"),
            },
        };
        let t = &out.totals;
        let end = match out
            .stop
            .map(|s| LevelStop::try_from(s).expect("known bits"))
        {
            None => End::Passes((t.distinct, t.gen_all, t.depth)),
            Some(LevelStop::Capacity(kind)) => End::Full(kind),
            Some(LevelStop::Replay(stop)) => {
                assert_ne!(stop.err & warpspec_abi::ERR_INVARIANT, 0, "{stop:?}");
                let mut tracer =
                    warpspec_metal::trace::Tracer::new(Admitted::check(&model).unwrap())
                        .expect("a tracer");
                let first = warpspec_trace::reconstruct_first_invariant(
                    &mut tracer,
                    &|code| model.meta().inv_failure(code).is_some(),
                    10_000,
                )
                .expect("the first failure");
                let Some(warpspec_abi::InvFailure::Violated(name)) =
                    model.meta().inv_failure(first.code)
                else {
                    panic!("no invariant is false at {first:?}")
                };
                End::Fails {
                    name: name.to_string(),
                    trace: first.path.states.len(),
                }
            }
        };
        (end, out.spill)
    }

    /// The model a check of the spec and cfg at these repository paths runs on Metal
    fn artifact(tla: &str, cfg: &str) -> RunnableGpu {
        let name = Path::new(tla).file_stem().and_then(|n| n.to_str());
        built(name.expect("a module name"), &source(tla), &source(cfg))
    }

    /// The model a check of the module `name` runs on Metal
    fn built(name: &str, tla: &str, cfg: &str) -> RunnableGpu {
        package(name, tla, cfg, None)
            .runnable_gpu(Dialect::Msl)
            .unwrap_or_else(|e| panic!("{name}: {e}"))
    }

    /// The report of the check `args` under `--gpu`, which Metal answers with exit `code`
    fn on_metal(args: &[&str], code: i32) -> Value {
        let args = [args, &["--gpu", "--json"]].concat();
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{args:?}: {v}");
        assert_eq!(v["backend"], "metal", "{args:?}: {v}");
        v
    }

    /// Asserts that the check `args` under `--gpu` stops because the buffer `full` filled, naming
    /// the flag `sized_by` that sizes it
    fn gpu_fills(args: &[&str], full: &str, sized_by: &str) {
        let args = [args, &["--gpu", "--json"]].concat();
        let out = run(&args);
        let v = json(&out);
        let why = format!("GPU search reached its {full} capacity limit");
        assert_stopped(&format!("{args:?}"), &out, &v, ("capacity", &why));
        let hint = v["error"]["hint"].as_str().expect("a hint");
        assert!(hint.contains(sized_by), "{args:?}: {v}");
        let b = &v["gpu_ineligible"]["blockers"][0];
        assert_eq!(b["kind"], "capacity", "{args:?}: {v}");
        assert_eq!(
            b["subject"],
            serde_json::json!({"kind": "flag", "name": sized_by}),
            "{args:?}: {v}"
        );
    }

    /// Asserts that `--gpu` refuses the check `args` for `why`, naming `subject` where one part
    /// of the spec is to blame, and gives no part of an answer
    fn gpu_refuses(args: &[&str], (kind, why): (&str, &str), blocker: &str) {
        let args = [args, &["--gpu", "--json"]].concat();
        let out = run(&args);
        let v = json(&out);
        assert_stopped(&format!("{args:?}"), &out, &v, (kind, why));
        assert_eq!(v["error"]["reason"], "unsupported", "{args:?}: {v}");
        assert_eq!(v["error"]["hint"], "run with --cpu", "{args:?}: {v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{args:?}: {v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], blocker,
            "{args:?}: {v}"
        );
    }

    /// The report of the default check of `args`, which ends with `code` on the CPU because
    /// the GPU cannot give the answer
    fn cpu_answers(args: &[&str], code: i32, blocker: &str) -> Value {
        on_cpu(args, code, ("cpu_fallback", blocker))
    }

    /// The report of a check of `args` that ends with `code` on the CPU, with and without
    /// `--gpu`, because Metal met a failure it cannot settle
    fn cpu_settles(args: &[&str], code: i32, blocker: &str) -> Value {
        let forced = on_cpu(&[args, &["--gpu"]].concat(), code, ("cpu_settled", blocker));
        let auto = on_cpu(args, code, ("cpu_settled", blocker));
        for field in ["result", "violation", "trace", "error"] {
            assert_eq!(forced[field], auto[field], "{args:?} {field}");
        }
        auto
    }

    fn on_cpu(args: &[&str], code: i32, (outcome, blocker): (&str, &str)) -> Value {
        let args = [args, &["--json"]].concat();
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{args:?}: {v}");
        assert_eq!(v["backend"], "cpu", "{args:?}: {v}");
        assert_eq!(v["gpu_ineligible"]["backend"], "metal", "{args:?}: {v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], outcome, "{args:?}: {v}");
        assert_eq!(
            v["gpu_ineligible"]["blockers"][0]["kind"], blocker,
            "{args:?}: {v}"
        );
        v
    }

    #[test]
    fn packed_set_quantifiers_match_tlc_on_metal() {
        for (spec, want) in [
            ("tests/specs/QuantPacked.tla", (2, 3, 2)),
            ("tests/specs/QuantShapes.tla", (1, 2, 1)),
            ("tests/specs/QuantMaps.tla", (1, 2, 1)),
        ] {
            let out = run(&["check", spec, "--gpu", "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(v["backend"], "metal", "{v}");
            assert_eq!(counts(&v), want, "{v}");
        }
    }

    #[test]
    fn a_one_word_model_keeps_a_bitmap_on_metal_unless_told_otherwise() {
        for (extra, dense) in [
            (&[][..], true),
            (&["--no-dense-bitmap"], false),
            (&["--slots", "2^18"], false),
        ] {
            let v = on_metal(&[&["check", "tests/specs/Grid.tla"], extra].concat(), 0);
            assert_eq!(counts(&v), (197_136, 673_217, 236), "{extra:?}: {v}");
            assert_eq!(
                v["runner"]["extra"]["dense"].is_object(),
                dense,
                "{extra:?}: {v}"
            );
        }
    }

    /// PaxosCommit with RM = 2 and 3 acceptors: TLC finds 1,321,761 distinct states,
    /// 16,959,159 generated, depth 28
    const PAXOS_COMMIT: [&str; 2] = [
        "specs/paxos_commit/PaxosCommit.tla",
        "specs/paxos_commit/PaxosCommit.cfg",
    ];
    const PAXOS_COMMIT_COUNTS: (u64, u64, u64) = (1_321_761, 16_959_159, 28);

    #[test]
    fn an_append_stored_past_its_operands_cap_keeps_the_successor_on_metal() {
        let out = run(&[
            "check",
            "tests/specs/PrunedAppendWide.tla",
            "--gpu",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(11), "{v}");
        assert_eq!(v["backend"], "metal", "{v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{v}");
        assert_eq!(
            trace[1]["vars"]["t"].as_array().map(Vec::len),
            Some(26),
            "{v}"
        );
    }

    #[test]
    fn paxos_commit_matches_tlc_on_metal() {
        let out = run(&["check", PAXOS_COMMIT[0], PAXOS_COMMIT[1], "--gpu", "--json"]);
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "metal");
        assert_eq!(v["device"], metal_fixture::gpu().name(), "{v}");
        assert_eq!(counts(&v), PAXOS_COMMIT_COUNTS);
        // no runner was built or cached
        assert!(v["cache"].is_null(), "{v}");
    }

    #[test]
    fn metal_refuses_the_modes_a_view_breaks() {
        // the compact set checks invariants before it drops views it holds, and the generated
        // Init keeps one state per view, so neither runs, on Metal as on the CPU
        for (mode, why) in [
            (&["--compact", "4096"][..], "--compact under the cfg's VIEW"),
            (&["--simulate"][..], "--simulate under the cfg's VIEW"),
        ] {
            let out = run(&[
                &[
                    "check",
                    "tests/specs/Countdown.tla",
                    "tests/specs/CountdownView.cfg",
                    "--gpu",
                    "--json",
                ][..],
                mode,
            ]
            .concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{mode:?}: {v}");
            assert!(
                v["error"]["message"].to_string().contains(why),
                "{mode:?}: {v}"
            );
        }
    }

    #[test]
    fn ewd998_pruned_checks_run_on_metal() {
        // EWD998's CONSTRAINT prunes states TLC still checks, which the Metal lowering checks
        // too, so Metal searches it with TLC's counts
        let cfg = [
            "specs/ewd998/EWD998.tla",
            "specs/ewd998/EWD998_N3_safety.cfg",
        ];
        let out = run(&["check", cfg[0], cfg[1], "--gpu", "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["backend"], "metal", "{v}");
        assert!(v["gpu_ineligible"].is_null(), "{v}");
        assert_eq!(counts(&v), (1_520_618, 11_238_019, 59));
    }

    #[test]
    fn an_initial_state_the_constraint_prunes_fails_on_metal() {
        // Init's only state is one the CONSTRAINT prunes, and it fails Inv: TLC reports it, so
        // every Metal search and the simulation must too, with no initial state to expand
        let spec = "specs/regress/SpillAllPruned.tla";
        let cpu = json(&run(&["check", spec, "--cpu", "--json"]));
        assert_eq!(cpu["violation"]["property"], "Inv", "{cpu}");
        let spill = tempfile::tempdir().expect("a spill directory");
        let spill = spill.path().to_str().expect("utf-8 path");
        for extra in [
            &[][..],
            &["--compact", "1024"][..],
            &["--compact", "1024", "--spill", spill][..],
            &["--simulate"][..],
        ] {
            let args = [&["check", spec, "--gpu", "--json"][..], extra].concat();
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{extra:?}: {v}");
            assert_eq!(v["backend"], "metal", "{extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{extra:?}: {v}");
            assert_eq!(v["trace"], cpu["trace"], "{extra:?}: {v}");
        }

        // the device searches themselves stop on it, before any trace
        let (_, art, x) = metal_fixture::all_pruned();
        assert_eq!(x, 1);
        let model = metal_fixture::model(&art);
        let init = (model.meta().first_init_failure(&[], &[]))
            .expect("Init's evidence")
            .expect("Init's failure")
            .stop;
        let plain = warpspec_metal::bfs::search(Admitted::check(&model).unwrap(), &growing(64))
            .expect("a search");
        assert_eq!(plain.plain.stop, Some(init));
        for spilled in [None, Some((Path::new(spill), 1))] {
            let out = compact::run(
                Admitted::check(&model).unwrap(),
                &compact_options(1024, spilled),
            )
            .expect("a search");
            assert_eq!(out.stop, Some(init), "{spilled:?}");
        }
    }

    #[test]
    fn a_pruned_violation_on_metal_matches_the_cpu() {
        // TLC: Inv is violated at x = 4, a successor Small prunes; Metal traces it to the
        // pruned state as the CPU runner does
        let cfg = [
            "specs/regress/TracePruned.tla",
            "specs/regress/TracePruned.cfg",
        ];
        let cpu = json(&run(&["check", cfg[0], cfg[1], "--cpu", "--json"]));
        let out = run(&["check", cfg[0], cfg[1], "--gpu", "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(v["trace"], cpu["trace"], "{v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{v}");
        assert_eq!(v["trace"][2]["pruned"], true, "{v}");
    }

    /// Two counters stepping from 0 to 255: TLC generates 130,561 states, 65,536 distinct, to
    /// depth 511, with no CHECK_DEADLOCK
    const GRID: &str = "---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < 255 /\\ x' = x + 1 /\\ y' = y
        \\/ y < 255 /\\ y' = y + 1 /\\ x' = x
====
";
    const GRID_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    /// The compact set and the spill tier keep TLC's counts on Metal, as `--gpu` and as searches
    /// of the model the check compiles, beside the CPU's exact check of the same spec. A missing
    /// Metal device fails the test
    #[test]
    fn compact_and_spill_on_metal_keep_tlc_counts() {
        use metal_fixture::{compact_options, growing, package, settle};
        use warpspec_abi::search_counts::WorkerStop;
        use warpspec_abi::wire::claim::{BfsExit, SearchExit};

        let dir = tempfile::tempdir().expect("temp dir");
        let spec = dir.path().join("Grid.tla");
        std::fs::write(&spec, GRID).expect("write spec");
        std::fs::write(spec.with_extension("cfg"), GRID_CFG).expect("write cfg");
        let cpu = run(&["check", spec.to_str().expect("utf-8"), "--cpu", "--json"]);
        let v = json(&cpu);
        assert_eq!(cpu.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (65_536, 130_561, 511), "{v}");

        let gpu = metal_fixture::gpu();
        let art = package("Grid", GRID, GRID_CFG, Some(32))
            .runnable_gpu(warpspec_lir::Dialect::Msl)
            .expect("an MSL artifact");
        let exit = settle(&art, &[], &growing(1 << 16)).expect("an exact Metal search");
        assert_eq!(
            exit.claim().outcome(),
            &SearchExit::Bfs(BfsExit::Finished {
                totals: WorkerStop {
                    initial: 1,
                    generated: 130_561,
                    distinct: 65_536,
                    queue: 0,
                    diameter: 511,
                },
                roots: 1,
            })
        );

        // 1,024 buckets hold about 8,000 states, so the 65,536 flush the compact set into
        // runs many times, and 64 KiB of host memory sends runs and chunks to files
        let model = metal_fixture::model(&art);
        let spill = dir.path().join("spill");
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = warpspec_metal::compact::run(
            Admitted::check(&model).unwrap(),
            &compact_options(1024, Some((&spill, 64 << 10))),
        )
        .expect("a spilled Metal search");
        assert_eq!(out.device, gpu.name());
        assert_eq!(out.stop, None);
        let t = out.totals;
        assert_eq!((t.distinct, t.gen_all, t.depth), (65_536, 130_561, 511));
        let report = out.spill.expect("the spill tier's report");
        assert!(report["flushes"].as_u64().expect("flushes") > 4, "{report}");
        assert!(
            report["file_runs"].as_u64().expect("file runs") > 0,
            "{report}"
        );
        assert_eq!(std::fs::read_dir(&spill).expect("spill dir").count(), 0);

        let (spec, tier) = (
            spec.to_str().expect("utf-8"),
            spill.to_str().expect("utf-8"),
        );
        let small = ["check", spec, "--compact", "1024", "--frontier", "2^12"];
        let spilled = ["--spill", tier, "--spill-ram", "64K"];
        let v = on_metal(&[&small[..], &spilled].concat(), 0);
        assert_eq!(counts(&v), (65_536, 130_561, 511), "{v}");
        let report = &v["runner"]["extra"]["spill"];
        assert!(report["flushes"].as_u64().expect("flushes") > 4, "{v}");
        assert!(report["file_runs"].as_u64().expect("file runs") > 0, "{v}");
        assert_eq!(std::fs::read_dir(&spill).expect("spill dir").count(), 0);
        let v = on_metal(&["check", spec, "--compact", "2^14"], 0);
        assert_eq!(counts(&v), (65_536, 130_561, 511), "{v}");
        assert_eq!(v["runner"]["extra"]["compact"]["buckets"], 1 << 14, "{v}");
        gpu_fills(&small, "compact_set_full", "--compact");

        // without --spill the set too small for the model stops on its typed capacity limit
        let full = warpspec_metal::compact::run(
            Admitted::check(&model).unwrap(),
            &compact_options(1024, None),
        )
        .expect_err("a compact set of 1,024 buckets cannot hold 65,536 states");
        assert!(
            matches!(
                full.downcast_ref::<warpspec_gpu::Limit>(),
                Some(warpspec_gpu::Limit::SetFull { buckets: 1024, .. })
            ),
            "{full:#}"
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
        // a single-invariant check settles and traces on the GPU alone, building no CPU runner
        let dir = tempfile::tempdir().expect("temp dir");
        let one_inv = dir.path().join("OneInv.cfg");
        std::fs::write(&one_inv, "INIT Init\nNEXT Next\nINVARIANT NotSolved\n").expect("write cfg");
        let gpu_only = run(&[
            "check",
            "tests/specs/Jugs.tla",
            one_inv.to_str().expect("utf-8"),
            "--gpu",
            "--json",
        ]);
        assert_eq!(gpu_only.status.code(), Some(12), "{}", stdout(&gpu_only));
        let v = json(&gpu_only);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["property"], "NotSolved", "{v}");
        let steps = v["trace"].as_array().expect("trace array");
        assert_eq!(steps.len(), 7, "{v}");
        assert_eq!(steps[6]["vars"]["big"], 4, "{v}");
        assert!(v["cache"].is_null(), "{v}");

        // with multiple invariants, Metal runs the search and hands TLC-order settling and the
        // trace to the CPU runner while keeping Metal as the reported backend
        let out = run(&["check", "tests/specs/Jugs.tla", "--gpu", "--json"]);
        assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
        let v = json(&out);
        assert_eq!(v["backend"], "metal", "{v}");
        assert_eq!(v["violation"]["property"], "NotSolved");
        let steps = v["trace"].as_array().expect("trace array");
        assert_eq!(steps.len(), 7, "{v}");
        assert_eq!(steps[6]["vars"]["big"], 4, "{v}");

        let bare = run(&[
            "check",
            "tests/specs/Jugs.tla",
            "--gpu",
            "--json",
            "--no-trace",
        ]);
        assert_eq!(bare.status.code(), Some(12));
        let v = json(&bare);
        assert_eq!(v["backend"], "metal", "{v}");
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
        let mut cmd = warpspec(args);
        cmd.env("PATH", format!("{}:/usr/bin:/bin", dir.display()))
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
        // TLC's text, the variables in the order it prints them
        assert_eq!(
            trace_text(&rich),
            r#"Error: Invariant Safe is violated.
Error: The behavior up to this point is:
State 1: <Initial predicate>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ msgs = {}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "idle" @@ p2 :> "idle" @@ p3 :> "idle")
/\ queue = <<>>
/\ seen = <<FALSE, FALSE>>
/\ trail = <<>>

State 2: <Enqueue(p1)>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ msgs = {}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "wait" @@ p2 :> "idle" @@ p3 :> "idle")
/\ queue = <<p1>>
/\ seen = <<TRUE, FALSE>>
/\ trail = <<>>

State 3: <Enqueue(p2)>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ msgs = {}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "idle")
/\ queue = <<p1, p2>>
/\ seen = <<TRUE, FALSE>>
/\ trail = <<>>

State 4: <Enqueue(p3)>
/\ hist = (p1 :> {} @@ p2 :> {} @@ p3 :> {})
/\ info = [count |-> 0, last |-> p1, ok |-> FALSE]
/\ msgs = {}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ seen = <<TRUE, FALSE>>
/\ trail = <<>>

State 5: <Send(p1, 0)>
/\ hist = (p1 :> {0, 7} @@ p2 :> {} @@ p3 :> {})
/\ info = [count |-> 1, last |-> p1, ok |-> TRUE]
/\ msgs = {[from |-> p1, val |-> 0]}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "done" @@ p2 :> "wait" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ seen = <<TRUE, TRUE>>
/\ trail = <<[who |-> p1, n |-> 0]>>

State 6: <Send(p2, 0)>
/\ hist = (p1 :> {0, 7} @@ p2 :> {1, 7} @@ p3 :> {})
/\ info = [count |-> 2, last |-> p2, ok |-> TRUE]
/\ msgs = {[from |-> p1, val |-> 0], [from |-> p2, val |-> 1]}
/\ pair = <<0, "x">>
/\ pc = (p1 :> "done" @@ p2 :> "done" @@ p3 :> "wait")
/\ queue = <<p1, p2, p3>>
/\ seen = <<TRUE, FALSE>>
/\ trail = <<[who |-> p1, n |-> 0], [who |-> p2, n |-> 0]>>

167 states generated, 131 distinct states found, 83 states left on queue.
"#
        );
        let on = json(&run_without_rust(
            dir.path(),
            &["check", "specs/regress/TraceRich.tla", "--gpu", "--json"],
        ));
        assert_eq!(on["backend"], "metal", "{on}");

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
                {"action": "Acquire", "call": "Acquire(P)", "state": 2,
                 "tla": {"owner": "[a |-> P, b |-> None]", "pc": "(P :> 1 @@ Q :> 0)"},
                 "vars": {"owner": {"a": "P", "b": "None"}, "pc": {"P": 1, "Q": 0}}},
                {"action": "Acquire", "call": "Acquire(Q)", "state": 3,
                 "tla": {"owner": "[a |-> P, b |-> Q]", "pc": "(P :> 1 @@ Q :> 1)"},
                 "vars": {"owner": {"a": "P", "b": "Q"}, "pc": {"P": 1, "Q": 1}}}
            ]),
            "{v}"
        );

        // the device cannot record an error evaluating an invariant, which the CPU then traces
        let choose = [
            "check",
            "specs/regress/ChooseNone.tla",
            "specs/regress/ChooseNoneInv.cfg",
        ];
        cpu_settles(&choose, 76, "unsupported_construct");
        let eval = run_without_rust(dir.path(), &choose);
        assert_eq!(eval.status.code(), Some(76), "{}", stdout(&eval));
        assert_eq!(
            trace_text(&eval),
            "Error: Evaluating invariant InvNone failed.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n2 states generated, 2 distinct states found, 0 states left on queue.\n"
        );

        let logged = std::fs::read_to_string(&calls).unwrap_or_default();
        assert!(
            logged.is_empty(),
            "warpspec ran the Rust toolchain:\n{logged}"
        );
    }

    #[test]
    fn a_trace_past_its_limit_is_left_out_of_a_gpu_answer() {
        // the limit counts the trace's own states, not the three copies of x' = 1 its last
        // level generates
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

        let short = run(&["check", spec, "--gpu", "--json", "--trace-limit", "1"]);
        assert_eq!(short.status.code(), Some(12), "{}", stdout(&short));
        let v = json(&short);
        assert_eq!(v["backend"], "metal");
        assert!(v["trace"].is_null(), "{v}");
        let notes = v["notes"].as_array().expect("notes");
        assert!(
            notes.contains(&Value::from(
                "no counterexample trace: trace exceeds --trace-limit"
            )),
            "{v}"
        );

        let enough = run(&["check", spec, "--gpu", "--json", "--trace-limit", "2"]);
        assert_eq!(enough.status.code(), Some(12), "{}", stdout(&enough));
        let v = json(&enough);
        let steps = v["trace"].as_array().expect("trace");
        assert_eq!(steps.len(), 2, "{v}");
        assert_eq!(steps[1]["vars"]["x"], 1, "{v}");
    }

    /// A sequence of up to 65,537 elements has no layout a compiled backend holds, so `--gpu`
    /// stops with no answer and the default check gives TLC's on the CPU, whichever invariants
    /// the cfg names
    #[test]
    fn a_layout_the_gpu_cannot_hold_checks_on_the_cpu() {
        let dir = tempfile::tempdir().expect("temp dir");
        let spec = long_seq_spec(dir.path());
        let one = dir.path().join("LongSeqOne.tla");
        std::fs::write(
            &one,
            "---- MODULE LongSeqOne ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = <<>>\nNext == Len(x) < 65537 /\\ x' = Append(x, 0)\nInv == x \\in Seq({0}) /\\ Len(x) <= 65537 /\\ x /= <<0, 0>>\n====\n",
        )
        .expect("write spec");
        std::fs::write(
            one.with_extension("cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write cfg");
        for spec in [spec, one] {
            let args = ["check", spec.to_str().expect("utf-8 temp dir")];
            let why = "a function over more than 64 values of one kind";
            gpu_refuses(&args, ("generation", why), "unsupported_construct");
            let v = cpu_answers(&args, 12, "unsupported_construct");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            assert_eq!(counts(&v), (3, 3, 3), "{v}");
            let xs: Vec<&Value> = (v["trace"].as_array().expect("a trace").iter())
                .map(|s| &s["tla"]["x"])
                .collect();
            assert_eq!(xs, ["<<>>", "<<0>>", "<<0, 0>>"], "{v}");
        }
    }

    /// A compact set that fills in the initial level stops the search with its capacity, and a
    /// state of that level that fails the invariant is the violation the exact search reports
    #[test]
    fn full_compact_set_on_metal_still_reports_the_violation() {
        // 301,000 initial states over two variables, whose ranges fit the compiled layout
        let tla = "---- MODULE CompactFull ----
EXTENDS Naturals
VARIABLES x, y
Small == ~(x = 300 /\\ y = 999)
Init == x \\in 0..300 /\\ y \\in 0..999
Next == UNCHANGED <<x, y>>
====
";
        let none = "INIT Init\nNEXT Next\n";
        let inv = "INIT Init\nNEXT Next\nINVARIANT Small\n";
        let mut opts = compact_options(16, None);
        (opts.chunk, opts.cands) = (1 << 16, 1 << 16);
        for cfg in [none, inv] {
            let (end, _) = compact_end(&built("CompactFull", tla, cfg), &opts);
            assert_eq!(end, End::Full(CapacityKind::CompactSetFull), "{cfg}");
        }
        let dir = tempfile::tempdir().expect("temp dir");
        let spec = dir.path().join("CompactFull.tla");
        std::fs::write(&spec, tla).expect("write spec");
        let full = dir.path().join("CompactFullNoInv.cfg");
        std::fs::write(&full, none).expect("write cfg");
        std::fs::write(spec.with_extension("cfg"), inv).expect("write cfg");
        let (spec, full) = (spec.to_str().expect("utf-8"), full.to_str().expect("utf-8"));
        let sized = ["--compact", "16", "--frontier", "2^16"];
        gpu_fills(
            &[&["check", spec, full][..], &sized].concat(),
            "compact_set_full",
            "--compact",
        );
        for sized in [&[][..], &sized] {
            let v = on_metal(&[&["check", spec][..], sized].concat(), 12);
            assert_eq!(v["violation"]["property"], "Small", "{v}");
            assert_eq!(
                v["trace"][0]["vars"],
                serde_json::json!({"x": 300, "y": 999}),
                "{v}"
            );
        }
    }

    /// The walk fills a 16-bucket compact set long before the violation, so the search reaches
    /// it only by spilling, and the GPU traces it all the same
    #[test]
    fn spilled_violation_on_metal_has_its_gpu_trace() {
        let dir = tempfile::tempdir().expect("a spill directory");
        let (spec, cfg) = ("tests/specs/SpillTrace.tla", "tests/specs/SpillTrace.cfg");
        let path = dir.path().to_str().expect("utf-8");
        let spilled = ["--spill", path, "--spill-ram", "0"];
        let args = ["check", spec, "--compact", "16", "--frontier", "64"];

        let art = artifact(spec, cfg);
        let sized = |spill| {
            let mut opts = compact_options(16, spill);
            (opts.chunk, opts.cands) = (64, 256);
            opts
        };
        let (end, _) = compact_end(&art, &sized(Some((dir.path(), 0))));
        let far = End::Fails {
            name: "NotFar".into(),
            trace: 121,
        };
        assert_eq!(end, far);
        assert_eq!(std::fs::read_dir(dir.path()).expect("spill dir").count(), 0);
        // the same set without --spill fills before the violation's level
        let (end, _) = compact_end(&art, &sized(None));
        assert_eq!(end, End::Full(CapacityKind::CompactSetFull));

        gpu_fills(&args, "compact_set_full", "--compact");

        // the spilled search's trace is the exact search's, the walk to the corner
        let exact = on_metal(&["check", spec], 12);
        let v = on_metal(&[&args[..], &spilled].concat(), 12);
        assert_eq!(v["trace"], exact["trace"], "{v}");
        assert!(v["runner"]["extra"]["compact"].is_object(), "{v}");
        assert_eq!(std::fs::read_dir(dir.path()).expect("spill dir").count(), 0);
        assert_eq!(v["violation"]["property"], "NotFar", "{v}");
        let steps = v["trace"].as_array().expect("trace array");
        assert_eq!(steps.len(), 121, "{v}");
        assert_eq!(steps[0]["vars"]["x"], 0, "{v}");
        assert_eq!(steps[120]["vars"]["x"], 60, "{v}");
        assert_eq!(steps[120]["vars"]["y"], 60, "{v}");
    }

    /// `compact_and_spill_check_invariants_only_on_new_orbits` on Metal
    #[test]
    fn compact_and_spill_on_metal_check_invariants_only_on_new_orbits() {
        gpu_orbit_checks();
    }

    /// A state of the level past a full frontier still has its invariants checked, and the
    /// violation outranks the full frontier, as TLC, with no frontier, reports it
    #[test]
    fn an_invariant_past_a_full_frontier_on_metal_still_fails() {
        let (spec, cfg) = (
            "tests/specs/LateFrontierInvariant.tla",
            "tests/specs/LateFrontierInvariant.cfg",
        );
        let model = metal_fixture::model(&artifact(spec, cfg));
        let fixed = warpspec_metal::bfs::search(Admitted::check(&model).unwrap(), &options(2, 2))
            .expect("a search");
        assert_eq!(
            LevelStop::try_from(fixed.plain.stop.expect("a full frontier")),
            Ok(LevelStop::Capacity(CapacityKind::FrontierFull))
        );
        let grown = warpspec_metal::bfs::search(Admitted::check(&model).unwrap(), &growing(2))
            .expect("a search");
        assert!(grown.plain.frontier > 2, "{:?}", grown.plain);
        let stop = grown.plain.stop.expect("the violation");
        assert_eq!(stop.err, warpspec_abi::ERR_INVARIANT);

        for sized in [&[][..], &["--frontier", "2"]] {
            let v = on_metal(&[&["check", spec][..], sized].concat(), 12);
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            assert_eq!(counts(&v), (5, 5, 2), "{v}");
            let xs: Vec<&Value> = (v["trace"].as_array().expect("a trace").iter())
                .map(|s| &s["vars"]["x"])
                .collect();
            assert_eq!(xs, [0, 4], "{v}");
        }
    }

    #[test]
    fn deadlock_on_metal_exits_11() {
        let out = run(&[
            "check",
            "tests/specs/Countdown.tla",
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

        // an action PROPERTY violation keeps no within-depth order on Metal, which hands it to
        // the CPU for TLC's first failure
        let action = [
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounterAction.cfg",
        ];
        let v = cpu_settles(&action, 13, "liveness");
        assert_eq!(v["violation"]["kind"], "action", "{v}");
        assert_eq!(v["violation"]["property"], "OnlyInc", "{v}");
        assert_eq!(
            super::action_trace(&v),
            ["Initial predicate", "Inc", "Inc", "Inc", "Reset"]
        );

        // the GPU liveness pass keeps its own graph, so --compact leaves the PROPERTIES to the
        // CPU, whose pass checks them beside it
        let compact = [
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounter.cfg",
            "--compact",
            "16",
        ];
        let out = run(&[&compact[..], &["--gpu", "--json"]].concat());
        let v = json(&out);
        let why = "the GPU liveness pass keeps its own state graph, which --compact does not hold";
        assert_stopped("--compact", &out, &v, ("runner", why));
        let hint = v["error"]["hint"].as_str().expect("a hint");
        assert!(hint.contains("--skip-liveness"), "{v}");
        let v = cpu_answers(&compact, 0, "mode");
        assert_eq!(counts(&v), (4, 5, 4), "{v}");
        let v = on_metal(&[&compact[..], &["--skip-liveness"]].concat(), 0);
        assert_eq!(counts(&v), (4, 5, 4), "{v}");
    }

    /// A fixed `--slots` holds the safety search, and the liveness recording fits the table it is
    /// given, though the safety search left one that size over half full
    #[test]
    fn a_fixed_slots_sizes_the_liveness_pass() {
        let (spec, cfg) = ("tests/specs/LiveSlots.tla", "tests/specs/LiveSlots.cfg");
        let v = on_metal(&["check", spec, cfg, "--slots", "262144"], 0);
        assert_eq!(counts(&v), (160_000, 320_001, 799), "{v}");
        assert_eq!(v["runner"]["extra"]["slots"], 262_144, "{v}");

        let model = metal_fixture::model(&artifact(spec, cfg));
        let sized = warpspec_metal::live::Options {
            slots_log2: 18,
            states: 160_000,
            edges: 320_000,
            group: warpspec_metal::DEFAULT_GROUP,
        };
        let pass = warpspec_metal::live::run(Admitted::check(&model).unwrap(), &sized)
            .expect("a liveness pass");
        assert_eq!(pass.totals.distinct, 160_000, "{pass:?}");
        assert!(
            matches!(pass.verdict, warpspec_gpu::live::Verdict::Holds),
            "{pass:?}"
        );
    }

    /// The liveness pass does not order an invariant the safety search found violated after a
    /// PROPERTY's initial predicate, which TLC reports first, so the CPU settles the check. A
    /// frontier that fills in the same search changes nothing, and one Init overfills starts none
    #[test]
    fn an_unsized_liveness_pass_goes_to_the_cpu() {
        let spec = "tests/specs/LiveFrontier.tla";
        let one = [
            "check",
            spec,
            "tests/specs/LiveFrontier.cfg",
            "--frontier",
            "1",
        ];
        let two = [
            "check",
            spec,
            "tests/specs/LiveFrontierInit.cfg",
            "--frontier",
            "1",
        ];
        gpu_fills(&two, "frontier_overflow", "--frontier");
        for v in [
            cpu_settles(&one, 13, "liveness"),
            cpu_settles(&one[..3], 13, "liveness"),
            cpu_answers(&two, 13, "capacity"),
            cpu_settles(&two[..3], 13, "liveness"),
        ] {
            assert_eq!(v["violation"]["kind"], "initial", "{v}");
            assert_eq!(v["violation"]["property"], "P", "{v}");
        }
    }

    /// A state variable of more than 64 bits spans the words of a state: such a model checks on
    /// Metal with TLC's counts, and its counterexample decodes on the GPU to the CPU's trace. A
    /// variable whose elements differ in kind holds interned handles instead, which the GPU
    /// refuses by the variable's name and the CPU checks with TLC's counts
    #[test]
    fn wide_variables_check_on_metal_as_on_the_cpu() {
        let dir = tempfile::tempdir().expect("temp dir");
        // TLC: 811 states generated, 243 distinct, depth 11; Inv fails after 55 generated and 35
        // distinct, at depth 4
        let tla = "---- MODULE WideFn ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \\in 1..5 |-> 0]
Next == \\E i \\in 1..5 : f[i] < 60000 /\\ f' = [f EXCEPT ![i] = @ + 30000]
TypeOK == \\A i \\in 1..5 : f[i] \\in {0, 30000, 60000}
Inv == ~(f[1] = 30000 /\\ f[5] = 60000)
====
";
        let spec = dir.path().join("WideFn.tla");
        std::fs::write(&spec, tla).expect("write spec");
        let spec = spec.to_str().expect("utf-8");
        let wide = |cfg: &str, code: i32, want: (u64, u64, u64)| {
            let path = dir.path().join("WideFn.cfg");
            std::fs::write(path, cfg).expect("write cfg");
            assert_eq!(package("WideFn", tla, cfg, None).layout().words(), 2);
            ["--gpu", "--cpu"].map(|b| {
                let out = run(&["check", spec, b, "--json"]);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(code), "{b}: {v}");
                assert_eq!(counts(&v), want, "{b}: {v}");
                assert_eq!(v["gpu_ineligible"], Value::Null, "{v}");
                assert_eq!(
                    v["backend"],
                    if b == "--gpu" { "metal" } else { "cpu" },
                    "{v}"
                );
                v
            })
        };
        let safe = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
        wide(safe, 0, (243, 811, 11));
        let bad = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
        for v in wide(bad, 12, (35, 55, 4)) {
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            let fs: Vec<&Value> = (v["trace"].as_array().expect("a trace").iter())
                .map(|s| &s["tla"]["f"])
                .collect();
            let want = [
                "<<0, 0, 0, 0, 0>>",
                "<<30000, 0, 0, 0, 0>>",
                "<<30000, 0, 0, 0, 30000>>",
                "<<30000, 0, 0, 0, 60000>>",
            ];
            assert_eq!(fs, want, "{v}");
        }

        for (spec, cfg, var, code, want) in [
            ("VariantMsgs", "VariantMsgs", "box", 0, (78, 109, 13)),
            ("VariantMsgs", "VariantMsgsTrace", "box", 12, (9, 9, 4)),
            ("DyadicMsgs", "DyadicMsgs", "w", 0, (10, 22, 6)),
        ] {
            let tla = format!("specs/regress/{spec}.tla");
            let cfg = format!("specs/regress/{cfg}.cfg");
            let args = ["check", &tla, &cfg];
            let why = format!("variable `{var}` holds handles into the interned-value arena");
            gpu_refuses(&args, ("generation", &why), "interned_handle");
            let v = cpu_answers(&args, code, "interned_handle");
            let b = &v["gpu_ineligible"]["blockers"][0];
            assert_eq!(
                b["subject"],
                serde_json::json!({"kind": "variable", "name": var}),
                "{v}"
            );
            assert_eq!(counts(&v), want, "{v}");
            if code == 12 {
                assert_eq!(v["violation"]["property"], "Inv", "{v}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(4), "{v}");
            }
        }
    }

    #[test]
    fn frontier_past_metals_counts_names_the_flag() {
        // the kernels count states in uints, so these sizes are past any Mac's GPU and none
        // allocates: 2^31 candidates under --compact, 2^32 frontier states without it, and a
        // --frontier whose level table would pass u64
        let spec = "tests/specs/Jugs.tla";
        for flags in [
            &["--compact", "16", "--frontier", "2^31"][..],
            &["--compact", "16", "--frontier", "2^62"],
            &["--frontier", "2^32"],
            &["--slots", "2^20", "--frontier", "2^32"],
        ] {
            let out = run(&[&["check", spec, "--gpu", "--json"][..], flags].concat());
            let v = json(&out);
            assert_stopped(&format!("{flags:?}"), &out, &v, ("capacity", "--frontier "));
            let b = &v["gpu_ineligible"]["blockers"][0];
            assert_eq!(b["kind"], "capacity", "{v}");
            assert_eq!(
                b["subject"],
                serde_json::json!({"kind": "flag", "name": "--frontier"}),
                "{v}"
            );
        }
        // the Metal searches refuse the same sizes, and name the count they hold
        let model = metal_fixture::model(&artifact(spec, "tests/specs/Jugs.cfg"));
        for frontier in [1 << 31, 1 << 62] {
            let mut opts = compact_options(16, None);
            opts.cands = frontier;
            let err = compact::run(Admitted::check(&model).unwrap(), &opts)
                .expect_err("too many candidates");
            assert!(format!("{err:#}").contains("2^31 - 1 states"), "{err:#}");
        }
        let err = warpspec_metal::bfs::search(
            Admitted::check(&model).unwrap(),
            &options(1 << 32, 1 << 32),
        )
        .expect_err("a frontier past the count");
        assert!(err.to_string().contains("frontier"), "{err}");

        // the default backend checks it on the CPU instead, which ignores --frontier
        let out = run(&[
            "check",
            "tests/specs/Jugs.tla",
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

    /// `--simulate --build-only` builds the simulation kernels' pipelines into the model's
    /// archive and says so, where the search's `--build-only` only compiles the MSL
    #[test]
    fn simulate_build_only_on_metal_keeps_its_pipelines() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let build = |extra: &[&str]| {
            let args = [
                &[
                    "check",
                    "tests/specs/Jugs.tla",
                    "--gpu",
                    "--build-only",
                    "--json",
                ][..],
                extra,
            ]
            .concat();
            // a cache of its own, so the archive count is this test's alone
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .env("WARPSPEC_TIER0", "off")
                .args(&args)
                .arg("--cache-dir")
                .arg(dir.path())
                .env_remove("WARPSPEC_CACHE_DIR")
                .env_remove("WARPSPEC_NO_GPU")
                .current_dir(repo())
                .output()
                .expect("run warpspec");
            assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
            json(&out)["notes"].to_string()
        };
        let archives = || {
            std::fs::read_dir(dir.path().join("v1/metal"))
                .into_iter()
                .flatten()
                .filter(|f| {
                    f.as_ref()
                        .is_ok_and(|f| f.path().extension().is_some_and(|x| x == "metalarchive"))
                })
                .count()
        };

        let search = build(&[]);
        assert!(search.contains("nothing was cached"), "{search}");
        assert_eq!(archives(), 0);
        let sim = build(&["--simulate"]);
        assert!(sim.contains("kept their pipelines in the cache"), "{sim}");
        assert_eq!(archives(), 1);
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
            ("tests/specs/Jugs.tla", 12),
            ("tests/specs/Countdown.tla", 11),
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
        let quiet = sim("tests/specs/Jugs.tla", &["--gpu", "--no-trace"], 12);
        assert!(quiet["trace"].is_null(), "{quiet}");

        // a standard-module division by zero computing a successor, whose trace names the
        // action and exits 255 as TLC does. The device cannot tell which of several choices
        // raised it, so the CPU settles it
        let spec = "specs/regress/TraceOverflow.tla";
        let args = ["check", spec, "--simulate", "--seed", "3"];
        let auto = cpu_settles(&args, 255, "unsupported_construct");
        let cpu = sim(spec, &["--cpu"], 255);
        assert_eq!(cpu["error"]["action"], "Div", "{cpu}");
        assert_eq!(auto["trace"], cpu["trace"], "{auto}");
        assert_eq!(auto["error"], cpu["error"], "{auto}");
        assert_eq!(simulation_counts(&auto), simulation_counts(&cpu), "{auto}");

        // the kernels check invariants and deadlock only, so --gpu refuses a model with
        // PROPERTIES, and the default backend hands it to the CPU, which cannot yet report
        // several temporal PROPERTIES of one walk as TLC does and stops too
        let live = [
            "check",
            "specs/regress/LiveCounter.tla",
            "specs/regress/LiveCounter.cfg",
            "--simulate",
        ];
        let why = "these walks require the interpreter for TLC runtime operations, properties or seeded draws";
        gpu_refuses(&live, ("generation", why), "cpu_only_builtin");
        let v = cpu_answers(&live, 1, "cpu_only_builtin");
        assert_eq!(v["error"]["kind"], "generation", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert!(v["simulation"].is_null(), "{v}");

        // without the PROPERTIES, the GPU simulates
        let out = run(&[&live[..], &["--gpu", "--skip-liveness", "--json"]].concat());
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        assert_eq!(json(&out)["backend"], "metal");
    }

    /// A buffer that overflows beside a deadlock or a Next evaluation error on Metal never
    /// lets the check report that secondary failure, since the successors it dropped were not
    /// checked: the ordered walk settles a compact, spilled or exact search on TLC's invariant
    /// violation, and a SYMMETRY state whose successors overflow one span, which no partial
    /// orbit can check, stops on its capacity
    #[test]
    fn capacity_overflow_beside_fault_on_metal_settles_to_tlc_verdict() {
        let dir = tempfile::tempdir().expect("temp dir");
        let spill = dir.path().join("spill");
        std::fs::create_dir_all(&spill).expect("spill dir");
        let det_dl = (
            "DetTblDl",
            "---- MODULE DetTblDl ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..300)\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0)\n\
               \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y>>)\n\
             Inv == x # 2\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let sym_dl = (
            "CompactSymDl",
            "---- MODULE CompactSymDl ----\n\
             EXTENDS Naturals, TLC\n\
             CONSTANTS a, b\n\
             VARIABLES x, y, p\n\
             Init == x = 0 /\\ y = 0 /\\ p = a\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1} /\\ p' = p)\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..300 /\\ p' = p)\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0 /\\ p' = b)\n\
               \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y, p>>)\n\
             Inv == x # 2\n\
             Perms == Permutations({a, b})\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS\n  a = a\n  b = b\nSYMMETRY Perms\n",
        );
        let det_enc = (
            "DetTblEnc",
            "---- MODULE DetTblEnc ----\n\
             EXTENDS Integers\n\
             VARIABLES x, y\n\
             Init == x = 0 /\\ y = 0\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in {0, 1})\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 3 /\\ y' \\in 1..300)\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0)\n\
               \\/ (x = 1 /\\ y = 1 /\\ x' = 1 \\div (x - 1) /\\ y' = 1)\n\
               \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y>>)\n\
             Inv == x # 2\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let plain_dl = (
            "FullDl",
            "---- MODULE FullDl ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, y, z, w\n\
             Init == x = 0 /\\ y = 0 /\\ z = 0 /\\ w = 0\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..63 /\\ UNCHANGED <<z, w>>)\n\
               \\/ (x = 1 /\\ x' = 2 /\\ z' \\in 0..63 /\\ UNCHANGED <<y, w>>)\n\
               \\/ (x = 2 /\\ ~(y = 1 /\\ z = 0) /\\ x' = 3 /\\ w' \\in 0..63 /\\ UNCHANGED <<y, z>>)\n\
               \\/ (x = 2 /\\ y = 0 /\\ z = 0 /\\ x' = 4 /\\ UNCHANGED <<y, z, w>>)\n\
               \\/ (x \\in {3, 4} /\\ UNCHANGED <<x, y, z, w>>)\n\
             Inv == x # 4\n\
             V == <<x, y, z, w>>\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        let view_late = (
            "FullLate",
            "---- MODULE FullLate ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, y, z, w\n\
             Init == x = 0 /\\ y = 0 /\\ z = 0 /\\ w = 0\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..63 /\\ UNCHANGED <<z, w>>)\n\
               \\/ (x = 1 /\\ x' = 2 /\\ z' \\in 0..63 /\\ UNCHANGED <<y, w>>)\n\
               \\/ (x = 2 /\\ ~(y = 63 /\\ z = 63) /\\ x' = 3 /\\ w' \\in 0..63 /\\ UNCHANGED <<y, z>>)\n\
               \\/ (x = 2 /\\ y = 62 /\\ z = 63 /\\ x' = 4 /\\ UNCHANGED <<y, z, w>>)\n\
               \\/ (x \\in {3, 4} /\\ UNCHANGED <<x, y, z, w>>)\n\
             Inv == x # 4\n\
             V == <<x, y, z, w>>\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n",
        );

        // the level that fills either buffer is the one that breaks Inv
        let table_dl = (
            "MetalPlainTblDl",
            "---- MODULE MetalPlainTblDl ----\n\
             EXTENDS Naturals\n\
             VARIABLES x, y, z\n\
             Init == x = 0 /\\ y = 0 /\\ z = 0\n\
             Next ==\n\
               \\/ (x = 0 /\\ x' = 1 /\\ y' \\in 0..600 /\\ z' = 0)\n\
               \\/ (x = 1 /\\ y < 600 /\\ x' = 3 /\\ y' = y /\\ z' \\in 1..600)\n\
               \\/ (x = 1 /\\ y = 0 /\\ x' = 2 /\\ y' = 0 /\\ z' = 0)\n\
               \\/ (x \\in {2, 3} /\\ UNCHANGED <<x, y, z>>)\n\
             Inv == x # 2\n\
             ====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );

        let bounded = |held, spill| {
            let mut opts = compact_options(64, spill);
            (opts.chunk, opts.cands) = (32, held);
            opts
        };
        // one state has 301 successors, which a buffer of 32 states cannot hold and one of
        // 1,024 can
        for (name, tla, cfg) in [det_dl, det_enc, sym_dl] {
            let art = built(name, tla, cfg);
            for spilled in [None, Some((spill.as_path(), 0))] {
                let (end, _) = compact_end(&art, &bounded(32, spilled));
                let full = End::Full(CapacityKind::FrontierFull);
                assert_eq!(end, full, "{name} {spilled:?}");
                let (end, _) = compact_end(&art, &bounded(1024, spilled));
                let inv = End::Fails {
                    name: "Inv".into(),
                    trace: 3,
                };
                assert_eq!(end, inv, "{name} {spilled:?}");
            }
        }
        assert_eq!(std::fs::read_dir(&spill).expect("spill dir").count(), 0);

        let small = ["--compact", "64", "--frontier", "32"];
        let spill_path = spill.to_str().expect("utf-8");
        let spilled = [&small[..], &["--spill", spill_path, "--spill-ram", "0"]].concat();
        let table = ["--slots", "262144"];
        let both = [&table[..], &["--frontier", "1024"]].concat();
        for ((name, tla, cfg), sizes) in [
            (det_dl, &[&small[..], &spilled[..]][..]),
            (det_enc, &[&small[..], &spilled[..]]),
            (sym_dl, &[&small[..], &spilled[..]]),
            (table_dl, &[&table[..], &both[..]]),
            (plain_dl, &[&table[..]]),
            (view_late, &[]),
        ] {
            let spec = dir.path().join(format!("{name}.tla"));
            std::fs::write(&spec, tla).expect("write tla");
            std::fs::write(spec.with_extension("cfg"), cfg).expect("write cfg");
            let spec = spec.to_str().expect("utf-8");
            let exact = on_metal(&["check", spec], 12);
            assert_eq!(exact["violation"]["property"], "Inv", "{name}: {exact}");
            for sizes in sizes {
                let args = [&["check", spec][..], sizes].concat();
                if cfg.contains("SYMMETRY") {
                    gpu_fills(&args, "frontier_full", "--frontier");
                    continue;
                }
                let v = on_metal(&args, 12);
                assert_eq!(v["violation"], exact["violation"], "{args:?}: {v}");
                assert_eq!(v["trace"], exact["trace"], "{args:?}: {v}");
                assert_eq!(counts(&v), counts(&exact), "{args:?}: {v}");
            }
            if name == "FullDl" {
                // its third level has 4,096 states, and only the one after it breaks Inv
                let args = [&["check", spec][..], &both].concat();
                gpu_fills(&args, "frontier_full", "--frontier");
            }
            if name == "FullLate" {
                // the table is full before the search reaches the last parents, one of which
                // breaks Inv
                let args = [&["check", spec][..], &table].concat();
                gpu_fills(&args, "table_full", "--slots");
            }
            if cfg.contains("VIEW") {
                // a compact search under a VIEW is refused on every device
                let args = ["check", spec, "--compact", "64", "--gpu", "--json"];
                let out = run(&args);
                let v = json(&out);
                let why = "--compact under the cfg's VIEW is not supported";
                assert_stopped(&format!("{args:?}"), &out, &v, ("generation", why));
                assert_eq!(v["error"]["reason"], "unsupported", "{args:?}: {v}");
            }
        }
        assert_eq!(std::fs::read_dir(&spill).expect("spill dir").count(), 0);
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
        "tests/specs/Jugs.tla",
        "tests/specs/Jugs.cfg",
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
fn function_set_assumes_are_checked_and_an_unevaluable_one_fails() {
    // TLC tests `Cap \in [{"a"} -> {n \in Nat : n > 0}]` without listing Nat, as the
    // generator now does: each value against the filter
    let out = run(&[
        "check",
        "tests/specs/UncheckedAssume.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "ok");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");

    // a value outside the codomain is TLC's false assumption, exit 10
    let out = run(&[
        "check",
        "tests/specs/FnSetAssumeFalse.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "error", "{v}");
    assert_eq!(v["error"]["kind"], "assumption", "{v}");
    assert_eq!(
        v["error"]["message"],
        "Assumption line 5, col 8 to line 5, col 45 of module FnSetAssumeFalse is false",
        "{v}"
    );

    // a number tested against a set of functions is TLC's evaluation error, exit 10, which
    // the negation around it must not turn into a pass
    let out = run(&[
        "check",
        "tests/specs/FnSetAssumeNotFn.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "error", "{v}");

    // TLC cannot list Nat for a quantifier, so the ASSUME is its evaluation error, exit 10,
    // rather than a check that passes without it, which would hide a FALSE one
    let out = run(&[
        "check",
        "tests/specs/AssumeUnevaluable.tla",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "error", "{v}");
    assert_eq!(v["error"]["kind"], "assumption", "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("the non-enumerable set Nat")),
        "{v}"
    );
    assert!(v["stats"].is_null() && v["violation"].is_null(), "{v}");

    // a failed Assert stops TLC before any state, with exit 10
    let out = run(&["check", "tests/specs/AssertAssume.tla", "--cpu"]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    assert!(
        stdout(&out).contains(
            "ASSUME at line 4, col 8 to line 4, col 38 of module AssertAssume: The first argument of Assert evaluated to FALSE; the second argument was:\n\"bad assumption\""
        ),
        "{}",
        stdout(&out)
    );
}

#[test]
fn an_assume_whose_assert_fails_exits_as_tlc_does() {
    // TLC fails evaluating the ASSUME and exits 10, as for a false one
    let out = run(&["check", "tests/specs/AssertAssume.tla", "--cpu", "--json"]);
    assert_eq!(out.status.code(), Some(10));
    let v = json(&out);
    assert_eq!(v["exit_code"], 10, "{v}");
}

#[test]
fn usage_error_with_json_prints_one_object() {
    let out = run(&["check", "tests/specs/Jugs.tla", "--json", "--threads", "0"]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["result"], "stopped");
    assert_eq!(v["exit_code"], 1);
    assert_eq!(v["error"]["kind"], "usage");
    assert_eq!(v["spec"], Value::Null);
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("--threads"), "{message}");

    // two flags that each force another processor
    let both = run(&["check", "tests/specs/Jugs.tla", "--json", "--cpu", "--gpu"]);
    assert_eq!(both.status.code(), Some(1));
    let v = json(&both);
    assert_eq!(v["error"]["kind"], "usage");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.contains("--cpu") && message.contains("--gpu"),
        "{message}"
    );

    // the labeled search behind --dump-dot and --coverage is a breadth-first search on the
    // CPU with its own visited set, which stops at the first violation, saves no checkpoint
    // and has no fixed table for --slots to size
    for flags in [
        &["--coverage", "--compact", "2^10"][..],
        &["--coverage", "--continue"],
        &["--dump-dot", "g.dot", "--continue"],
        &["--coverage", "--dfid", "3"],
        &["--coverage", "--simulate"],
        &["--dump-dot", "g.dot", "--checkpoint", "ck"],
        &["--coverage", "--recover", "ck"],
        &["--coverage", "--slots", "1"],
        &["--dump-dot", "g.dot", "--slots", "2^20"],
        &["--dump-states", "s.dump", "--continue"],
        &["--dump-states", "s.dump", "--dump-dot", "g.dot"],
        // a TLA+ file whose name is no module name, which SANY would not read back
        &["--dump-trace-tla", "broken-name.tla"],
        // TLC writes no counterexample file under -dfid, and under -continue only at a
        // deadlock, where `warpspec tlc` writes it. `check` keeps its own refusal of the pair
        &["--dump-trace-json", "t.json", "--continue"],
        &["--dump-trace-tla", "t.tla", "--dfid", "3"],
    ] {
        let out = run(&[&["check", "tests/specs/Jugs.tla", "--json"][..], flags].concat());
        assert_eq!(out.status.code(), Some(1), "{flags:?}");
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "usage", "{flags:?}");
        let message = v["error"]["message"].as_str().expect("a message");
        let other = flags.iter().rfind(|f| f.starts_with("--")).expect("a flag");
        assert!(message.contains(other), "{flags:?}: {message}");
    }
    // two dumps into one file, which TLC writes one over the other
    let both = run(&[
        "check",
        "tests/specs/Jugs.tla",
        "--json",
        "--dump-trace-json",
        "both",
        "--dump-trace-tla",
        "both",
    ]);
    assert_eq!(both.status.code(), Some(1));
    let v = json(&both);
    assert_eq!(v["error"]["kind"], "usage", "{v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.starts_with("--dump-trace-json and --dump-trace-tla would both be written to "),
        "{message}"
    );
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
    let cache = harness::cache_dir().with_file_name("cli-test-cache-build-target");
    // the cache outlives the test: another warpspec build left its own target directory, and a
    // runner kept from an earlier run would build nothing
    match std::fs::remove_dir_all(cache.join("v1")) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("clear the cache: {e}"),
        _ => {}
    }
    std::fs::create_dir_all(cache.join(".cargo")).expect("create the cache's .cargo");
    std::fs::write(
        cache.join(".cargo/config.toml"),
        format!("[build]\ntarget = \"{host}\"\n"),
    )
    .expect("write the cargo config");

    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_TIER0", "off")
        .args([
            "check",
            "tests/specs/Jugs.tla",
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
        ])
        .arg("--cache-dir")
        .arg(&cache)
        .env_remove("WARPSPEC_CACHE_DIR")
        .current_dir(repo())
        .output()
        .expect("run warpspec");
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    assert_eq!(json(&out)["violation"]["property"], "NotSolved");
    // one runtime, so one target directory, keyed by its hash
    let targets: Vec<PathBuf> = std::fs::read_dir(cache.join("v1/targets"))
        .expect("read targets/")
        .map(|e| e.expect("directory entry").path())
        .collect();
    assert_eq!(targets.len(), 1, "{targets:?}");
    assert!(
        targets[0]
            .join("target")
            .join(&host)
            .join("release")
            .is_dir(),
        "the config moved the build under targets/<hash>/target/{host}"
    );
}

#[test]
fn violation_prints_counterexample_trace_and_no_trace_omits_it() {
    let human = run(&["check", "tests/specs/Jugs.tla", "--cpu"]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(12), "{text}");
    assert!(
        text.contains("Error: Invariant NotSolved is violated."),
        "{text}"
    );
    assert!(text.contains("State 1: <Initial predicate>"), "{text}");
    assert!(text.contains("big = 4"), "{text}");

    let with_trace = run(&["check", "tests/specs/Jugs.tla", "--cpu", "--json"]);
    assert_eq!(with_trace.status.code(), Some(12));
    let v = json(&with_trace);
    let steps = v["trace"].as_array().expect("trace array");
    assert_eq!(steps.len(), 7, "{v}");
    assert_eq!(steps[6]["vars"]["big"], 4, "{v}");

    let without_trace = run(&[
        "check",
        "tests/specs/Jugs.tla",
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
    // with no fairness x may stutter anywhere below N: TLC's search prints the behavior that
    // climbs to 2 first
    assert_eq!(
        v["violation"]["lasso"],
        serde_json::json!({"stem": 2, "cycle": 1})
    );
    let lasso = &v["lasso_trace"];
    let xs = |part: &str| -> Vec<Value> {
        (lasso[part].as_array().expect("states").iter())
            .map(|s| s["vars"]["x"].clone())
            .collect()
    };
    assert_eq!(xs("stem"), [0, 1], "{v}");
    assert_eq!(xs("cycle"), [2], "{v}");
    assert_eq!(
        lasso["back_to"],
        serde_json::json!({"state": 3, "action": "Stuttering"})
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
    // a shortest behavior through the step that violates it, as TLC prints one
    assert_eq!(
        action_trace(&v),
        ["Initial predicate", "Inc", "Inc", "Inc", "Reset"]
    );
}

/// The action into each state of a check's `trace`
fn action_trace(v: &serde_json::Value) -> Vec<&str> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["action"].as_str().expect("an action"))
        .collect()
}

/// SYMMETRY over sequences, functions and variant records holding model values counts as TLC
/// does, with handles for images outside the packed type. Temporal PROPERTIES under SYMMETRY are
/// checked over every state, reaching the verdict and lasso the spec has without SYMMETRY
#[test]
fn symmetry_nested_values_and_liveness_match_tlc() {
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
    // TLC counts under interpreter, JIT, and automatic selection
    for (dir, spec, cfg, want) in [
        ("specs/regress", "SymSeqRec", "SymSeqRec", (62, 131, 10)),
        ("specs/regress", "SymNested", "SymNested", (1648, 4074, 18)),
        ("specs/regress", "SymVariant", "SymVariant", (16, 30, 6)),
        ("specs/regress", "SymAcross", "SymAcross", (24, 93, 2)),
        ("specs/regress", "SymZeroWidth", "SymZeroWidth", (2, 3, 2)),
        ("specs/regress", "SymShapes", "SymShapes", (131, 17031, 3)),
        (
            "specs/regress",
            "SymShapeSet",
            "SymShapeSet",
            (131, 17031, 3),
        ),
        ("specs/regress", "SymSingleton", "SymSingleton", (3, 5, 2)),
        ("specs/regress", "SymEmptySeq", "SymEmptySeq", (1, 4, 1)),
        // sets that meet in no variable, then sets that do. Taking SymFactorCoupled's sets one
        // after another would count 49 states
        ("specs/regress", "SymFactor", "SymFactor", (280, 1961, 13)),
        ("specs/regress", "SymFactor", "SymFactor3", (210, 1471, 13)),
        (
            "specs/regress",
            "SymFactorCoupled",
            "SymFactorCoupled",
            (43, 159, 13),
        ),
        ("specs/regress", "SymMapBag", "SymMapBag", (9, 38, 6)),
        (
            "specs/sym/SimplifiedFastPaxos",
            "Paxos",
            "Paxos",
            (1207, 13290, 22),
        ),
        ("specs/sym/Paxos", "MCVoting", "MCVoting", (77, 451, 11)),
        (
            "specs/sym/GermanProtocol",
            "MCGermanData",
            "MCGermanData",
            (852, 2493, 19),
        ),
    ] {
        for backend in ["interp", "jit", "auto"] {
            let o = run(&[
                "check",
                &format!("{dir}/{spec}.tla"),
                &format!("{dir}/{cfg}.cfg"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&o);
            // their shapes are sets of functions no compiled backend lists
            if backend == "jit" && matches!(spec, "SymShapes" | "SymShapeSet") {
                let why = ("generation", "an infinite set as a value");
                assert_stopped(spec, &o, &v, why);
                assert_eq!(v["error"]["reason"], "unsupported", "{spec}: {v}");
                continue;
            }
            assert_eq!(o.status.code(), Some(0), "{cfg} {backend}: {v}");
            match backend {
                "interp" | "jit" => assert_eq!(v["cpu_backend"], backend, "{cfg} {backend}: {v}"),
                _ => assert!(
                    matches!(v["cpu_backend"].as_str(), Some("interp" | "jit")),
                    "{cfg} {backend}: {v}"
                ),
            }
            assert_eq!(counts(&v), want, "{cfg} {backend}");
        }
    }

    // initial-state, [][A]_v and []P properties: the reduced search checks them, as TLC's does
    let safety = check("SymLive", "SymLiveSafety");
    assert_eq!(safety.status.code(), Some(0), "{}", stdout(&safety));
    let v = json(&safety);
    assert_eq!(counts(&v), (9, 17, 6));
    assert!(v["symmetry_liveness"].is_null(), "{v}");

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
        for backend in ["interp", "jit", "auto"] {
            let sym = check_on(spec, cfg, backend);
            let vs = json(&sym);
            match backend {
                "interp" | "jit" => assert_eq!(vs["cpu_backend"], backend, "{cfg} {backend}: {vs}"),
                _ => assert!(
                    matches!(vs["cpu_backend"].as_str(), Some("interp" | "jit")),
                    "{cfg} {backend}: {vs}"
                ),
            }
            assert_eq!(vs["symmetry_liveness"]["mode"], "unreduced", "{cfg}: {vs}");
            assert_eq!(vs["symmetry_liveness"]["sound"], true, "{cfg}: {vs}");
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
        for backend in ["interp", "jit", "auto"] {
            let o = check_on(spec, spec, backend);
            let v = json(&o);
            if matches!(backend, "interp" | "jit") {
                assert_eq!(v["cpu_backend"], backend, "{spec} {backend}: {v}");
            }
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

/// A temporal check under SYMMETRY searches every state and says so, with the PROPERTIES that
/// need a tableau. In OrbitConstraint the ACTION_CONSTRAINT names one of the permuted values:
/// TLC 2026.11.28 (`-workers 1`) reports a lasso through `x = a, phase = "R"`, a state the
/// constraint prunes, and without SYMMETRY the lasso asserted here (exit 13 both times)
#[test]
fn a_temporal_check_under_symmetry_searches_every_state_and_says_so() {
    let orbit = "tests/specs/OrbitConstraint.tla";
    let dir = tempfile::tempdir().expect("temp dir");
    let plain = dir.path().join("Plain.cfg");
    let cfg = std::fs::read_to_string(repo().join("tests/specs/OrbitConstraint.cfg")).unwrap();
    std::fs::write(&plain, cfg.replace("SYMMETRY Sym\n", "")).unwrap();
    let state = |state: u32, x: &str, phase: &str, action: &str| {
        serde_json::json!({
            "state": state,
            "action": action,
            "vars": {"phase": phase, "x": x},
            "tla": {"phase": format!("{phase:?}"), "x": x},
        })
    };
    let lasso = serde_json::json!({
        "stem": [state(1, "a", "start", "Initial predicate")],
        "cycle": [
            state(2, "b", "R", "EnterR"),
            state(3, "b", "S", "StepR"),
            state(4, "b", "L", "StepS"),
        ],
        "back_to": {"state": 2, "action": "StepL"},
    });
    for backend in ["interp", "jit", "auto"] {
        let check = |args: &[&str]| {
            let fixed = ["check", "--cpu", "--json", "--cpu-backend", backend];
            let out = run(&[&fixed, args].concat());
            (out.status.code(), json(&out))
        };
        for (args, want) in [
            (vec![orbit], (4, 7, 3)),
            (vec![orbit, plain.to_str().unwrap()], (7, 11, 3)),
        ] {
            for traced in [true, false] {
                let flag: &[&str] = if traced { &[] } else { &["--no-trace"] };
                let (code, v) = check(&[&args, flag].concat());
                assert_eq!(code, Some(13), "{backend} {args:?}: {v}");
                assert_eq!(v["violation"]["property"], "Prop", "{backend}: {v}");
                assert_eq!(counts(&v), want, "{backend} {args:?}");
                let expected = if traced { &lasso } else { &Value::Null };
                assert_eq!(v["lasso_trace"], *expected, "{backend} {args:?}: {v}");
            }
        }

        for (spec, cfg, tableau) in [
            ("SymFairExit", "SymFairExit", &[][..]),
            ("SymMutex", "SymMutexSFStarve", &["Starve"]),
            ("SymTableau", "SymTableau", &["Prop"]),
        ] {
            let (tla, cfg) = (
                format!("specs/regress/{spec}.tla"),
                format!("specs/regress/{cfg}.cfg"),
            );
            let (_, v) = check(&[&tla, &cfg]);
            let how = serde_json::json!({
                "mode": "unreduced",
                "sound": true,
                "tableau_properties": tableau,
            });
            assert_eq!(v["symmetry_liveness"], how, "{backend} {cfg}: {v}");
            // a check with no temporal part has nothing to say about it
            let (code, v) = check(&[&tla, &cfg, "--skip-liveness"]);
            assert_eq!(code, Some(0), "{backend} {cfg}: {v}");
            assert!(v["symmetry_liveness"].is_null(), "{backend} {cfg}: {v}");
        }
    }
}

/// The retired option stays a usage error, which says that it can be dropped
#[test]
fn the_retired_orbit_liveness_option_can_be_dropped() {
    let flag = "--unsafe-symmetry-liveness";
    let out = run(&["check", "specs/regress/SymEdges.tla", flag]);
    assert_eq!(out.status.code(), Some(1));
    assert!(out.stdout.is_empty());
    let text = String::from_utf8_lossy(&out.stderr).into_owned();
    let out = run(&["check", "specs/regress/SymEdges.tla", "--json", flag]);
    assert_eq!(out.status.code(), Some(1));
    let v = json(&out);
    assert_eq!(v["error"]["kind"], "usage", "{v}");
    for said in [text.as_str(), v["error"]["message"].as_str().unwrap()] {
        assert!(
            said.contains(&format!("unexpected argument '{flag}'")),
            "{said}"
        );
        assert!(said.contains("use the full state graph"), "{said}");
        assert!(said.contains("can be dropped"), "{said}");
        assert!(!said.contains(&format!("-- {flag}")), "{said}");
    }
    // an option no release had gets no such advice
    let out = run(&["check", "specs/regress/SymEdges.tla", "--unsafe-symmetry"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(!String::from_utf8_lossy(&out.stderr).contains("dropped"));
}

/// SYMMETRY over a sparse set, whose permuted members' keys the image sorts again, and over
/// sequences wider than a word, one of whose model value fields crosses the boundary between
/// its words, finds TLC's orbits on both CPU backends; the counts are TLC's, from
/// specs/regress/manifest.json
#[test]
fn symmetry_over_sparse_sets_and_wide_sequences_matches_tlc() {
    for (spec, want) in [
        ("specs/regress/SymSparse.tla", (7, 13, 3)),
        ("specs/regress/SymWideSeq.tla", (4, 5, 3)),
        ("specs/regress/SymWideSplit.tla", (24, 27, 17)),
    ] {
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let o = run(&[
                "check",
                spec,
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&o);
            assert_eq!(o.status.code(), Some(0), "{spec} {backend}: {v}");
            assert_eq!(counts(&v), want, "{spec} {backend}: {v}");
        }
    }
}

/// An action's `\E` and the `ENABLED` its fairness asks for walk a 300-member universe in
/// loops, a `[][A]_v` property whose `A` forks into 2^36 branches is staged as one Boolean,
/// and liveness under a VIEW is checked on the graph of views; each verdict and pass's counts
/// are TLC's, from specs/regress/manifest.json
#[test]
fn loops_wide_steps_and_view_liveness_match_tlc() {
    for (spec, cfg, code, want) in [
        ("LoopMembers", "LoopMembers", 0, Some((2107, 4201, 4))),
        ("LoopMembers", "LoopMembersUnfair", 13, None),
        ("BoxFork", "BoxFork", 0, Some((64, 194, 7))),
        ("BoxFork", "BoxForkFail", 13, None),
        ("ViewLive", "ViewLive", 0, Some((2, 3, 2))),
        ("ViewLive", "ViewLiveFail", 13, None),
    ] {
        let tla = format!("specs/regress/{spec}.tla");
        let cfg = format!("specs/regress/{cfg}.cfg");
        let o = run(&["check", &tla, &cfg, "--cpu", "--threads", "1", "--json"]);
        let v = json(&o);
        assert_eq!(o.status.code(), Some(code), "{cfg}: {v}");
        match want {
            Some(want) => assert_eq!(counts(&v), want, "{cfg}: {v}"),
            None => assert_eq!(v["result"], "violation", "{cfg}: {v}"),
        }
    }
    // the failing property is the one TLC names
    let v = json(&run(&[
        "check",
        "specs/regress/BoxFork.tla",
        "specs/regress/BoxForkFail.cfg",
        "--cpu",
        "--json",
    ]));
    assert_eq!(v["violation"]["property"], "Fails", "{v}");
}

/// Under a VIEW the tableau reads each successor Next generates rather than its view's state,
/// a tableau node first reached at an explored view through another of its states is refused,
/// parallel steps to a view with different action atoms (where TLC's verdict flips with `-fp`)
/// are refused, and a lasso closes on a state of its first state's view with the step TLC
/// takes; a witness search tries every disjunct at a value, with the conjuncts after it,
/// before the next value; `[A]_v` and `<<A>>_v` in an action skip the subscript A decides,
/// `<<A>>_v` walks A first, and `ENABLED [A]_v` reads v only where A has no witness; and an
/// inferred set widens past its integer room for a few rounds. Each verdict and pass's counts
/// are TLC's, from specs/regress/manifest.json
#[test]
fn view_edges_witness_order_and_subscripts_match_tlc() {
    enum Tlc {
        /// Distinct states, states generated and depth
        Pass(u64, u64, u64),
        /// An error evaluating the named invariant
        EvalError(&'static str),
        /// An error evaluating the named action property
        ActionEvalError(&'static str),
        /// An error evaluating an atom of the named temporal property, TLC's general error
        LivenessEvalError(&'static str),
        /// The named invariant violated by a trace of the given length
        Violation(&'static str, usize),
        /// TLC's verdict on the named temporal property rests on a tableau node it expands
        /// from a successor the graph of views does not hold, so the check refuses it
        Refused(&'static str),
        /// Two steps from one state reach the same (view, tableau) node with different action
        /// atoms, where TLC's verdict depends on `-fp`, so the check refuses it
        RefusedEdge(&'static str),
    }
    for (spec, cfg, want) in [
        // TLC flips on ViewEdge between -fp 0 (violated) and -fp 34 (passes) because Left and
        // the stutter both reach (view 0, q0) with different <<Next>>_x bits
        ("ViewEdge", "ViewEdge", Tlc::RefusedEdge("ReachesTwo")),
        // TLC reports Response violated with 1 distinct state: x = 1 reaches the node
        // pending x = 2 at x = 0's view, explored already, which TLC expands from x = 1
        (
            "ViewTableau",
            "ViewTableauResponse",
            Tlc::Refused("Response"),
        ),
        ("ViewTableau", "ViewTableauReaches", Tlc::Pass(1, 2, 1)),
        (
            "ViewTableau",
            "ViewTableauError",
            Tlc::LivenessEvalError("ReachesOneError"),
        ),
        // TLC flips on both ViewEdgeOrder configs between -fp 0 and -fp 34 because Wrong and
        // Right both reach (view 0, q0) with different <<Right>>_x bits
        ("ViewEdgeOrder", "ViewEdgeOrder", Tlc::RefusedEdge("Live")),
        (
            "ViewEdgeOrder",
            "ViewEdgeOrderFirst",
            Tlc::RefusedEdge("Live"),
        ),
        ("WitnessOrder", "WitnessOrder", Tlc::EvalError("Inv")),
        (
            "ActionWitnessOrder",
            "ActionWitnessOrder",
            Tlc::ActionEvalError("Prop"),
        ),
        ("WitnessNested", "WitnessNestedErr", Tlc::EvalError("Inv")),
        ("WitnessNested", "WitnessNestedOk", Tlc::Pass(2, 4, 1)),
        ("BoxShortCircuit", "BoxShortCircuit", Tlc::Pass(2, 4, 1)),
        ("AngleShortCircuit", "AngleShortCircuit", Tlc::Pass(2, 4, 1)),
        ("SetRoom", "SetRoom", Tlc::Pass(4, 8, 2)),
        (
            "WitnessSuffix",
            "WitnessSuffixErr",
            Tlc::EvalError("InvErr"),
        ),
        ("WitnessSuffix", "WitnessSuffixOk", Tlc::Pass(2, 4, 1)),
        ("SetRoomRounds", "SetRoomRounds", Tlc::Pass(5, 7, 3)),
        ("CopyBagRoom", "CopyBagRoom", Tlc::Pass(7, 11, 3)),
        ("CopyUnionRoom", "CopyUnionRoom", Tlc::Pass(3, 4, 3)),
        ("WideSetRoom", "WideSetRoom", Tlc::Violation("TypeOK", 2)),
        ("AngleWalk", "AngleWalk", Tlc::Pass(2, 3, 2)),
        ("AngleWitness", "AngleWitness", Tlc::Pass(2, 4, 1)),
        (
            "BoxEnabledShortCircuit",
            "BoxEnabledShortCircuit",
            Tlc::Pass(2, 4, 1),
        ),
    ] {
        let tla = format!("specs/regress/{spec}.tla");
        let cfg = &format!("specs/regress/{cfg}.cfg")[..];
        let o = run(&["check", &tla, cfg, "--cpu", "--threads", "1", "--json"]);
        let v = json(&o);
        match want {
            Tlc::Pass(d, g, depth) => {
                assert_eq!(o.status.code(), Some(0), "{cfg}: {v}");
                assert_eq!(counts(&v), (d, g, depth), "{cfg}: {v}");
            }
            Tlc::EvalError(name) => {
                // TLC 2026.11.28 stops with this message on the initial state it checks
                assert_eq!(o.status.code(), Some(75), "{cfg}: {v}");
                assert_eq!(v["error"]["kind"], "evaluation", "{cfg}: {v}");
                assert_eq!(v["error"]["invariant"], name, "{cfg}: {v}");
                assert_eq!(
                    v["error"]["message"], "The second argument of \\div is 0.",
                    "{cfg}: {v}"
                );
            }
            Tlc::ActionEvalError(name) => {
                assert_eq!(
                    v["error"]["kind"], "action_property_evaluation",
                    "{cfg}: {v}"
                );
                assert_eq!(v["error"]["property"], name, "{cfg}: {v}");
            }
            Tlc::LivenessEvalError(name) => {
                assert_eq!(o.status.code(), Some(255), "{cfg}: {v}");
                assert_eq!(v["error"]["kind"], "liveness_evaluation", "{cfg}: {v}");
                let atom = v["error"]["atom"].as_str().unwrap_or_default();
                assert!(atom.starts_with(&format!("{name}:")), "{cfg}: {v}");
            }
            Tlc::Violation(name, len) => {
                assert_eq!(o.status.code(), Some(12), "{cfg}: {v}");
                assert_eq!(v["violation"]["property"], name, "{cfg}: {v}");
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(len), "{cfg}: {v}");
            }
            Tlc::Refused(name) => {
                let why = (
                    "runner",
                    "distinct successors with one VIEW can start a revisit",
                );
                assert_stopped(cfg, &o, &v, why);
                assert_eq!(v["error"]["reason"], "unsupported", "{cfg}: {v}");
                // the JIT asked for by name says which PROPERTY's tableau it is
                let args = ["check", &tla, cfg, "--cpu", "--cpu-backend", "jit"];
                let o = run(&[&args[..], &["--threads", "1", "--json"]].concat());
                let v = json(&o);
                let tableau = format!("{name}'s tableau");
                assert_stopped(cfg, &o, &v, ("runner", &tableau));
                assert_eq!(v["error"]["reason"], "unsupported", "{cfg}: {v}");
            }
            Tlc::RefusedEdge(name) => {
                assert_eq!(o.status.code(), Some(1), "{cfg}: {v}");
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    message.contains("different action atoms") && message.contains(name),
                    "{cfg}: {v}"
                );
            }
        }
    }
    // two trips around the view cycle return to the initial concrete state, on every engine
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", "auto"]) {
        let spec = [
            "specs/regress/ViewLive.tla",
            "specs/regress/ViewLiveFail.cfg",
        ];
        let on = ["--cpu", "--cpu-backend", backend, "--json"];
        let o = run(&[&["check"][..], &spec, &on].concat());
        let v = json(&o);
        assert_eq!(o.status.code(), Some(13), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Settles", "{backend}: {v}");
        let lasso = &v["lasso_trace"];
        let states: Vec<_> = lasso["cycle"]
            .as_array()
            .expect("a cycle")
            .iter()
            .map(|s| (s["vars"]["x"].clone(), s["vars"]["n"].clone()))
            .collect();
        assert_eq!(
            states,
            [
                (serde_json::json!(0), serde_json::json!(0)),
                (serde_json::json!(1), serde_json::json!(1)),
                (serde_json::json!(0), serde_json::json!(2)),
                (serde_json::json!(1), serde_json::json!(3))
            ],
            "{backend}: {v}"
        );
        assert_eq!(lasso["stem"], serde_json::json!([]), "{backend}: {v}");
        assert_eq!(lasso["back_to"]["state"], 1, "{backend}: {v}");
        assert_eq!(lasso["back_to"]["action"], "Next", "{backend}: {v}");
    }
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
    // TLC stops on the Assert with its exit code for one, 14
    assert_eq!(act.status.code(), Some(14), "{}", stdout(&act));
    let act_v = json(&act);
    assert_eq!(act_v["result"], "error");
    assert_eq!(act_v["error"]["kind"], "action_property_assert");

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
    // TLC evaluates the constant guard as it builds the tableau and stops with its general
    // error, 255
    assert_eq!(if_out.status.code(), Some(255), "{}", stdout(&if_out));
    let if_v = json(&if_out);
    assert_eq!(if_v["result"], "error");
    assert_eq!(if_v["error"]["kind"], "temporal_evaluation");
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
                // a name may be a location, `line 23, col 9 to ... of module M`
                let name = rest
                    .split(" is violated")
                    .next()
                    .expect("a name")
                    .to_string();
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
        let (out, v) = continued(&["check", "tests/specs/ContinueGrid.tla"]);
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
            "tests/specs/ContinueGrid.tla",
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
        let first = run(&["check", "tests/specs/ContinueGrid.tla", "--cpu", "--json"]);
        let v = json(&first);
        assert_eq!(first.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "NotXTwo");
        assert_eq!(counts(&v), (4, 4, 3));
        assert!(v.get("violations").is_none(), "{v}");
    }

    #[test]
    fn the_deadlock_tlc_stops_at_ends_the_search() {
        // TLC -continue meets NotTwo at x = 2, then stops at its first deadlock, x = 11 at
        // depth 2, with the totals there; the deadlock at x = 5 lies past the stop
        let stops = tlc("continue_deadlock-continue-w1.log");
        let (out, v) = continued(&["check", "tests/specs/ContinueDeadlock.tla"]);
        assert_eq!(out.status.code(), Some(11), "{v}");
        assert_eq!(v["result"], "deadlock", "{v}");
        let bfs = &v["compiled_bfs"];
        let at = (&bfs["distinct"], &bfs["generated"], &bfs["depth"]);
        let want = (stops.distinct, stops.generated, stops.depth);
        assert_eq!(at, (&json!(want.0), &json!(want.1), &json!(want.2)), "{v}");
        assert_eq!(want, (5, 5, 3));
        assert_eq!(bfs["queue"], 1, "{v}");
        assert_eq!(v["invariants_before_stop"], json!(["NotTwo"]), "{v}");
        assert!(v.get("violations").is_none_or(Value::is_null), "{v}");
        assert_eq!(steps(&v["trace"]), stops.first["deadlock"]);
    }

    #[test]
    fn pruned_states_count_once_per_generated_copy() {
        // Next generates each step twice and the CONSTRAINT prunes x = 3: TLC -continue reports
        // Small at the kept x = 2 once and at the pruned x = 3 once for each copy
        let want = tlc("continue_pruned-continue-w1.log");
        let (out, v) = continued(&["check", "tests/specs/ContinuePruned.tla"]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(counts(&v), (want.distinct, want.generated, want.depth));
        assert_eq!(counts(&v), (3, 7, 3));
        let found = v["violations"].as_array().expect("violations");
        assert_eq!(found.len(), 1, "{v}");
        assert_eq!(found[0]["name"], "Small");
        assert_eq!(found[0]["states"].as_u64(), Some(want.failed["Small"]));
        assert_eq!(want.failed["Small"], 3);
        assert_eq!(steps(&found[0]["trace"]), want.first["Small"]);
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
            "tests/specs/ContinueGrid.tla",
            "tests/specs/ContinueGridClean.cfg",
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
                "tests/specs/ContinueWide.tla",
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
    fn a_property_of_several_clauses_is_a_failure_for_each() {
        // TLC names each []P clause of Both by where it is written and reports 4 and 3 states,
        // the first at depth 3 and the second at depth 7
        let want = tlc("continue_grid_property-continue-w1.log");
        let (out, v) = continued(&[
            "check",
            "tests/specs/ContinueGrid.tla",
            "tests/specs/ContinueGridProperty.cfg",
        ]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(counts(&v), (want.distinct, want.generated, want.depth));
        let found = v["violations"].as_array().expect("violations");
        let clauses = [
            (
                "line 23, col 9 to line 23, col 17 of module ContinueGrid",
                4,
                3,
            ),
            (
                "line 23, col 22 to line 23, col 34 of module ContinueGrid",
                3,
                7,
            ),
        ];
        assert_eq!(found.len(), clauses.len(), "{v}");
        for (f, (name, states, depth)) in found.iter().zip(clauses) {
            assert_eq!(f["name"], name, "{v}");
            assert_eq!(f["states"].as_u64(), Some(want.failed[name]), "{name}");
            assert_eq!(f["states"], states, "{name}");
            assert_eq!(f["depth"], depth, "{name}");
            assert_eq!(steps(&f["trace"]), want.first[name], "{name}");
        }
    }

    /// Every invariant an initial state fails, on the backend a machine without cargo runs: the
    /// JIT checks each invariant alone through the model ABI, as the rustc runner does, and
    /// stops at one it fails to evaluate, as TLC -continue stops
    #[test]
    fn co_failing_invariants_are_reported_without_cargo() {
        let path = path_without_cargo();
        // a cache of its own, so no runner an earlier check built with cargo stands in
        let cache = tempfile::tempdir().expect("temp dir");
        let check = |spec: &str, backend: &str| {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .env("WARPSPEC_TIER0", "off")
                .args(["check", spec, "--cpu", "--continue", "--json"])
                .args(["--cpu-backend", backend, "--cache-dir"])
                .arg(cache.path())
                .env("PATH", &path)
                .env_remove("WARPSPEC_CACHE_DIR")
                .env_remove("WARPSPEC_CPU_BACKEND")
                .current_dir(repo())
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(v["cpu_backend"], backend, "{v}");
            let found: Vec<(String, String)> = v["violations"]
                .as_array()
                .expect("violations")
                .iter()
                .map(|f| (f["kind"].to_string(), f["name"].to_string()))
                .collect();
            (out.status.code(), v, found)
        };
        let pair = |kind: &str, name: &str| (format!("{kind:?}"), format!("{name:?}"));
        let backend = "jit";
        // the compiler can prove both comparisons with a constant on the right
        let spec = cache.path().join("Both.tla");
        std::fs::write(&spec,"---- MODULE Both ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv1 == x # 0\nInv2 == x # 0\n====").unwrap();
        std::fs::write(
            spec.with_extension("cfg"),
            "INIT Init NEXT Next INVARIANTS Inv1 Inv2 CHECK_DEADLOCK FALSE",
        )
        .unwrap();
        let (code, v, found) = check(spec.to_str().unwrap(), backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(
            found,
            [pair("invariant", "Inv1"), pair("invariant", "Inv2")],
            "{backend}: {v}"
        );
        for f in v["violations"].as_array().expect("violations") {
            assert_eq!(f["states"].as_u64(), Some(1), "{backend}: {v}");
            assert_eq!(
                f["trace"].as_array().map(Vec::len),
                Some(1),
                "{backend}: {v}"
            );
        }

        // Inv1 divides by zero there, so Inv2, which fails too, is never checked; TLC exits
        // 75 inside Init with 1 distinct, 1 generated, depth 1
        let (code, v, found) = check("tests/specs/ContinueAllEvalError.tla", "interp");
        assert_eq!(code, Some(75), "{backend}: {v}");
        assert_eq!(
            crate::harness::continued_counts(&v),
            (1, 1, 1),
            "{backend}: {v}"
        );
        assert_eq!(found, [pair("evaluation", "Inv1")], "{backend}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv1", "{backend}: {v}");
    }

    #[test]
    fn an_error_stops_the_continued_search_at_tlc_totals() {
        // 10 \div (2 - x) fails at x = 2, after the successor x = 3 that the first disjunct
        // generated, so TLC finds no deadlock there
        let (out, v) = continued(&["check", "specs/regress/GuardErr.tla"]);
        // the Integers module's error, which TLC -continue exits 255 on and stops at, with 4
        // generated, 4 distinct and x = 3 left on the queue
        assert_eq!(out.status.code(), Some(255), "{v}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{v}");
        let bfs = &v["compiled_bfs"];
        let at = (
            &bfs["distinct"],
            &bfs["generated"],
            &bfs["depth"],
            &bfs["queue"],
        );
        assert_eq!(at, (&json!(4), &json!(4), &json!(4), &json!(1)), "{v}");
        assert_eq!(v["invariants_before_stop"], json!([]), "{v}");

        // each message once: the human report prints them from the summary, not the runner's log
        let human = run(&["check", "specs/regress/GuardErr.tla", "--cpu", "--continue"]);
        let text = stdout(&human);
        assert_eq!(human.status.code(), Some(255), "{text}");
        assert_eq!(
            text.matches("Error: Evaluating Next failed").count(),
            1,
            "{text}"
        );
        let limited = run(&[
            "check",
            "tests/specs/ContinueGrid.tla",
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

        let (full, v) = continued(&["check", "tests/specs/ContinueGrid.tla", "--slots", "2"]);
        assert_eq!(full.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "capacity");
        let hint = v["error"]["hint"].as_str().expect("hint");
        assert!(
            hint.contains("--slots") && !hint.contains("--compact"),
            "{hint}"
        );
    }

    #[test]
    fn continue_requires_cpu_and_accepts_compact_storage() {
        let spec = "tests/specs/ContinueGrid.tla";
        let out = run(&["check", spec, "--continue", "--gpu", "--json"]);
        let v = json(&out);
        let why = ("runner", "--continue requires a CPU search");
        assert_stopped("--gpu", &out, &v, why);
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");

        // TLC -continue: 6 states generated, 5 distinct, depth 5, Inv failing at x = 1 alone
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            for storage in [&[][..], &["--compact", "1024"]] {
                let out = run(&[
                    &["check", "specs/regress/GuardedEnumCounter.tla"][..],
                    &["--continue", "--cpu", "--cpu-backend", backend, "--json"],
                    storage,
                ]
                .concat());
                let v = json(&out);
                let at = format!("{backend} {storage:?}");
                assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                assert_eq!(counts(&v), (5, 6, 5), "{at}: {v}");
                assert_eq!(
                    v["violations"].as_array().map(Vec::len),
                    Some(1),
                    "{at}: {v}"
                );
                assert_eq!(v["violations"][0]["name"], "Inv", "{at}: {v}");
                assert_eq!(v["violations"][0]["states"], 1, "{at}: {v}");
            }
        }

        // TLC -continue: NotXTwo fails at 4 states and SumBelowSix at 3, by the trace TLC prints
        // for each
        for storage in [&[][..], &["--compact", "1024"]] {
            let args = [
                &["check", spec, "--continue", "--cpu", "--json"][..],
                storage,
            ]
            .concat();
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{storage:?}: {v}");
            assert_eq!(counts(&v), (20, 32, 8), "{storage:?}: {v}");
            let failed: Vec<_> = (v["violations"].as_array().expect("violations").iter())
                .map(|f| (f["name"].as_str(), f["states"].as_u64()))
                .collect();
            let want = [(Some("NotXTwo"), Some(4)), (Some("SumBelowSix"), Some(3))];
            assert_eq!(failed, want, "{storage:?}: {v}");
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
    assert_eq!(v["checkpoint"]["depth"], 30, "{v}");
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
    let other = run(&["check", "tests/specs/Jugs.tla", "--json", "--recover", d]);
    let v = json(&other);
    assert_eq!(other.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("the checkpoint is of a different model")),
        "{v}"
    );
    // the liveness pass keeps no checkpoint, so asking for one with it is refused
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
    let why = ("runner", "temporal PROPERTIES of a checkpointed search");
    assert_stopped("LiveCounterUnfair", &live, &v, why);
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
    assert!(!live_dir.join("manifest.json").exists(), "{v}");
}

#[test]
fn violation_after_recover_prints_the_trace_from_init() {
    let dir = fresh_dir("checkpoint-cli-jugs");
    let d = dir.to_str().expect("utf-8");
    let paused = warpspec(&[
        "check",
        "tests/specs/Jugs.tla",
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
    assert!(
        text.contains(&format!(
            "Paused: the search is saved in the checkpoint at {d}."
        )),
        "{text}"
    );

    let human = run(&["check", "tests/specs/Jugs.tla", "--recover", d]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(12), "{text}");
    assert!(
        text.contains("Error: Invariant NotSolved is violated."),
        "{text}"
    );
    assert!(text.contains("State 1: <Initial predicate>"), "{text}");
    let out = run(&["check", "tests/specs/Jugs.tla", "--json", "--recover", d]);
    let v = json(&out);
    let steps = v["trace"].as_array().expect("trace array");
    assert_eq!(steps.len(), 7, "{v}");
    assert_eq!(steps[0]["action"], "Initial predicate", "{v}");
    assert_eq!(steps[6]["vars"]["big"], 4, "{v}");
}

/// Nested sets and sequences count as TLC counts them, a trace prints their values, and a
/// checkpoint saves the arena of the values no packed layout holds, so a recovered search
/// reads the same handles
#[test]
fn interned_values_match_tlc_and_survive_a_checkpoint() {
    let spec = "specs/regress/InternSymSeqs.tla";
    let cpu = |spec: &str, cfg: &str, extra: &[&str]| -> (Output, Value) {
        let out = run(&[&["check", spec, cfg, "--cpu", "--json"][..], extra].concat());
        let v = json(&out);
        (out, v)
    };

    // a sequence of sequences that SelectSeq filters, which SYMMETRY permutes inside
    let (out, v) = cpu(spec, "specs/regress/InternSymSeqs.cfg", &[]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (115, 223, 8), "{v}");

    // a set of sets over a universe of 2^15 values that SYMMETRY permutes, each image of which
    // sorts its members again, and its trace prints the sets
    let sym = "specs/regress/InternSym.tla";
    let (out, v) = cpu(sym, "specs/regress/InternSym.cfg", &[]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (31, 86, 3), "{v}");
    let (out, v) = cpu(sym, "specs/regress/InternSymTrace.cfg", &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Small", "{v}");
    let steps = v["trace"].as_array().expect("trace array");
    assert_eq!(steps.len(), 3, "{v}");
    assert_eq!(steps[0]["tla"]["groups"], "{}", "{v}");
    let last = steps[2]["vars"]["groups"]
        .as_array()
        .expect("groups as a JSON list");
    assert_eq!(last.len(), 2, "{v}");
    assert!(
        last.iter()
            .all(|t| t.as_array().is_some_and(|t| t.len() == 13)),
        "{v}"
    );

    // a set of sets with no SYMMETRY
    let sets = run(&[
        "check",
        "specs/regress/InternSetOfSets.tla",
        "--cpu",
        "--json",
    ]);
    let v = json(&sets);
    assert_eq!(sets.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (482, 1366, 4), "{v}");

    // nested sequences filtered with a LAMBDA, and membership in Seq(Seq(Nat)) and Int
    // tested without listing them
    let shapes = run(&["check", "specs/regress/InternShapes.tla", "--cpu", "--json"]);
    let v = json(&shapes);
    assert_eq!(shapes.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (107, 152, 9), "{v}");

    // an invariant's set of runtime sequences too many to list
    let temps = run(&["check", "specs/regress/InternTemps.tla", "--cpu", "--json"]);
    let v = json(&temps);
    assert_eq!(temps.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (121, 121, 5), "{v}");

    // the trace prints the least image of each state, as TLC does
    let trace_cfg = "specs/regress/InternSymSeqsTrace.cfg";
    let trace = [
        "<<>>",
        "<<<<p1>>>>",
        "<<<<p1>>, <<p1, p1>>>>",
        "<<<<p1>>, <<p1, p1>>, <<p1, p1, p1, p1>>>>",
    ];
    let tla = |v: &Value| -> Vec<String> {
        v["trace"]
            .as_array()
            .expect("trace array")
            .iter()
            .map(|s| s["tla"]["q"].as_str().expect("q as TLA+").to_string())
            .collect()
    };
    let (out, v) = cpu(spec, trace_cfg, &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Short", "{v}");
    assert_eq!(tla(&v), trace, "{v}");

    // a paused search saves the arena beside the frontier where the model interns values, and
    // recovering it ends with TLC's verdict and counts and a trace whose handles still decode
    for (name, model, code, pause, want) in [
        (
            "checkpoint-packed",
            "specs/regress/InternSymSeqs",
            0,
            "3",
            (115, 223, 8),
        ),
        (
            "checkpoint-interned",
            "specs/regress/InternActionNest",
            0,
            "3",
            (158, 727, 8),
        ),
        (
            "checkpoint-interned-trace",
            "tests/specs/PrunedSeqMaps",
            12,
            "1",
            (2, 3, 2),
        ),
    ] {
        let spec = &format!("{model}.tla")[..];
        let cfg = &format!("{model}.cfg")[..];
        let dir = fresh_dir(name);
        let d = dir.to_str().expect("utf-8");
        let paused = warpspec(&[
            "check",
            spec,
            cfg,
            "--json",
            "--checkpoint",
            d,
            "--checkpoint-interval",
            "0",
        ])
        .env("TLAGPU_PAUSE_AT_DEPTH", pause)
        .output()
        .expect("run warpspec");
        let v = json(&paused);
        assert_eq!(paused.status.code(), Some(3), "{v}");
        let manifest: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.join("manifest.json")).expect("manifest"),
        )
        .expect("manifest JSON");
        let data = dir.join(manifest["data"].as_str().expect("data dir"));
        let arena = std::fs::metadata(data.join("arena.bin")).map(|m| m.len());
        assert_eq!(
            manifest["intern"]["bytes"].as_u64(),
            arena.ok(),
            "{manifest}"
        );
        // the sequences of InternSymSeqs all pack
        assert_eq!(
            manifest["intern"].is_null(),
            name == "checkpoint-packed",
            "{manifest}"
        );

        let (done, v) = cpu(spec, cfg, &["--recover", d]);
        assert_eq!(done.status.code(), Some(code), "{v}");
        assert_eq!(counts(&v), want, "{v}");
        if code == 0 {
            assert_eq!(v["checkpoint"]["recovered_depth"], 3, "{v}");
            continue;
        }
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let rows: Vec<&str> = (v["trace"].as_array().expect("trace array").iter())
            .map(|s| s["tla"]["s"].as_str().expect("s as TLA+"))
            .collect();
        assert_eq!(
            rows,
            ["<<>>", "<<[a |-> 0]>>", "<<[a |-> 0], [a |-> 1, b |-> 1]>>"],
            "{v}"
        );

        // the recovered states' handles mean nothing without their arena, so a damaged one
        // stops the recovery
        let path = data.join("arena.bin");
        let mut bytes = std::fs::read(&path).expect("read arena.bin");
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        std::fs::write(&path, bytes).expect("write arena.bin");
        let (bad, v) = cpu(spec, cfg, &["--recover", d]);
        assert_eq!(bad.status.code(), Some(1), "{v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("arena.bin is truncated or corrupt")),
            "{v}"
        );
    }
}

/// Loops over interned values evaluate as TLC does: each iteration's `TLCSet` acts, strings
/// follow TLC's order, the first of several bounds varies fastest, a tuple bound or a body
/// that is no Boolean raises TLC's error, and a function set's described domain is listed.
/// Each spec's counts or verdict are TLC's (`specs/regress/manifest.json`)
#[test]
fn interned_loops_follow_tlc() {
    // each spec with what TLC reports for it
    enum Tlc {
        /// Distinct states, states generated and depth
        Pass(u64, u64, u64),
        /// An error evaluating invariant `Bad`
        EvalError,
        /// Invariant `Bad` violated
        Violation,
    }
    let cases = [
        ("InternLoopEffects", Tlc::Pass(4, 4, 4)),
        ("InternChooseStrings", Tlc::Pass(2, 2, 2)),
        ("InternLoopBool", Tlc::EvalError),
        ("InternTupleBind", Tlc::EvalError),
        ("InternLoopOrder", Tlc::Pass(3, 3, 3)),
        ("InternLazyProduct", Tlc::Pass(2, 2, 2)),
        ("InternLazyDomain", Tlc::Pass(2, 2, 2)),
        ("InternNewNames", Tlc::Violation),
        ("InternLazyKind", Tlc::EvalError),
        ("InternModelNat", Tlc::Pass(2, 2, 2)),
        ("InternFunDomain", Tlc::Pass(2, 2, 2)),
        ("InternProdStop", Tlc::Pass(1, 1, 1)),
        ("InternSkippedNames", Tlc::Violation),
        ("InternDomainKinds", Tlc::EvalError),
        ("InternRecFieldOrder", Tlc::EvalError),
        ("InternRecFieldOrderRev", Tlc::Pass(2, 2, 2)),
        ("InternSkippedMemo", Tlc::Violation),
        ("InternSkippedMemoNest", Tlc::Violation),
    ];
    for (name, want) in cases {
        let spec = format!("specs/regress/{name}.tla");
        let out = run(&["check", &spec, "--cpu", "--json"]);
        let v = json(&out);
        match want {
            Tlc::Pass(d, g, depth) => {
                assert_eq!(out.status.code(), Some(0), "{name}: {v}");
                assert_eq!(counts(&v), (d, g, depth), "{name}: {v}");
            }
            Tlc::EvalError => {
                // TLC's exit for an invariant it fails to evaluate
                assert_eq!(out.status.code(), Some(76), "{name}: {v}");
                assert_eq!(v["error"]["kind"], "evaluation", "{name}: {v}");
                assert_eq!(v["error"]["invariant"], "Bad", "{name}: {v}");
            }
            Tlc::Violation => {
                assert_eq!(out.status.code(), Some(12), "{name}: {v}");
                assert_eq!(v["violation"]["property"], "Bad", "{name}: {v}");
            }
        }
    }
}

/// `warpspec check` where `cargo` and `rustc` name nothing, so a check that reached for either
/// fails rather than finding the toolchain on PATH
fn run_without_toolchain(args: &[&str]) -> Output {
    warpspec(args)
        .env("CARGO", "/nonexistent")
        .env("RUSTC", "/nonexistent")
        .env_remove("RUSTC_WRAPPER")
        .output()
        .expect("run warpspec")
}

/// TLC's verdict for a regress model, from specs/regress/manifest.json: its spec, cfg and
/// result, with its distinct states, states generated and depth when it passes
fn regress_verdict(cfg_stem: &str) -> (String, String, String, Option<(u64, u64, u64)>) {
    let manifest: Value = serde_json::from_str(
        &std::fs::read_to_string(repo().join("specs/regress/manifest.json")).expect("manifest"),
    )
    .expect("manifest JSON");
    let cfg = format!("specs/regress/{cfg_stem}.cfg");
    for module in manifest["modules"].as_array().expect("modules") {
        for m in module["models"].as_array().expect("models") {
            if m["path"] == cfg.as_str() {
                let n = |k: &str| m[k].as_u64();
                let counts = match (n("distinctStates"), n("totalStates"), n("stateDepth")) {
                    (Some(d), Some(g), Some(depth)) => Some((d, g, depth)),
                    _ => None,
                };
                return (
                    module["path"].as_str().expect("spec").to_string(),
                    cfg,
                    m["result"].as_str().expect("result").to_string(),
                    counts,
                );
            }
        }
    }
    panic!("{cfg} is not in specs/regress/manifest.json")
}

/// Asserts a JSON report gives TLC's `result` (as specs/regress/manifest.json words it), with
/// its counts when it passes
fn assert_tlc_verdict(
    name: &str,
    out: &Output,
    v: &Value,
    result: &str,
    want: Option<(u64, u64, u64)>,
) {
    let code = out.status.code();
    match result.split_once(": ") {
        None if result == "success" => {
            assert_eq!(code, Some(0), "{name}: {v}");
            assert_eq!(Some(counts(v)), want, "{name}: {v}");
        }
        None if result == "evaluation error" => {
            assert_eq!(code, Some(76), "{name}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{name}: {v}");
        }
        None if result == "deadlock failure" => assert_eq!(code, Some(11), "{name}: {v}"),
        Some(("safety failure", p)) => {
            assert_eq!(code, Some(12), "{name}: {v}");
            assert_eq!(v["violation"]["property"], p, "{name}: {v}");
        }
        Some(("liveness failure", p)) => {
            assert_eq!(code, Some(13), "{name}: {v}");
            assert_eq!(v["violation"]["property"], p, "{name}: {v}");
        }
        _ => panic!("{name}: no assertion for TLC's {result}"),
    }
}

/// `--max-code-mb` and `--max-temps` set the generator's limits and key the cached model: a
/// set over 400 values packs as a bitset under the default limit and matches TLC, and a limit
/// the model passes stops generation, naming the flag that raises it. Over 600 values the code
/// is more than 1 MB
#[test]
fn generator_limits_are_flags_that_key_the_model() {
    let spec = "specs/regress/CodeLimit.tla";
    let check = |extra: &[&str]| -> (Output, Value) {
        let out = run(&[
            &["check", spec, "--cpu", "--cpu-backend", "jit", "--json"][..],
            extra,
        ]
        .concat());
        let v = json(&out);
        (out, v)
    };

    // TLC's counts (results/tlc/regress/code_limit-w1.log), on tier 0 and JIT
    let out_auto = run(&["check", spec, "--cpu", "--json"]);
    let v_auto = json(&out_auto);
    assert_eq!(out_auto.status.code(), Some(0), "{v_auto}");
    assert_eq!(counts(&v_auto), (602, 1002, 3), "{v_auto}");

    let (out, v) = check(&[]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (602, 1002, 3), "{v}");
    let (out, v) = check(&["--max-code-mb", "0"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (602, 1002, 3), "{v}");

    // the model the default limit cached is not the one a 1 MB limit gives
    let (out, v) = check(&["--max-code-mb", "1"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (602, 1002, 3), "{v}");
    let dir = tempfile::tempdir().expect("a temporary directory");
    let larger = dir.path().join("CodeLimit.tla");
    let text = std::fs::read_to_string(spec).expect("the spec");
    std::fs::write(&larger, text.replace("1..400", "1..600")).expect("write the spec");
    std::fs::copy("specs/regress/CodeLimit.cfg", larger.with_extension("cfg")).expect("the cfg");
    let check_larger = |extra: &[&str]| {
        let spec = larger.to_str().expect("a UTF-8 path");
        let args = ["check", spec, "--cpu", "--cpu-backend", "jit", "--json"];
        let out = run(&[&args[..], extra].concat());
        let v = json(&out);
        (out, v)
    };
    let (out, v) = check_larger(&[]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1002, 1602, 3), "{v}");
    let (out, v) = check_larger(&["--max-code-mb", "1"]);
    let why = (
        "capacity",
        "generated Rust bytes (--max-code-mb): ",
        "exceeds the limit of 1048576",
    );
    assert_stopped("--max-code-mb 1", &out, &v, (why.0, why.1));
    assert_stopped("--max-code-mb 1", &out, &v, (why.0, why.2));
    // a higher limit lets it through
    let (out, v) = check_larger(&["--max-code-mb", "2"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (1002, 1602, 3), "{v}");

    let (out, v) = check(&["--max-temps", "200"]);
    assert_stopped(
        "--max-temps 200",
        &out,
        &v,
        ("capacity", "temporary count (--max-temps): "),
    );
    let (out, v) = check(&["--max-temps", "1000"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (602, 1002, 3), "{v}");
}

/// The `InternAction` models of `specs/regress`, each with the action that fails in it
const INTERNED_ACTIONS: [(&str, Option<&str>); 5] = [
    ("InternActionExists", None),
    ("InternActionNest", None),
    ("InternActionRecords", None),
    ("InternActionError", Some("Past")),
    ("InternActionErrorNone", Some("None")),
];

/// An action's `\E` over a set of interned values that assigns inside walks the members as a
/// loop level of one slot, beside a second bound or inside another `\E`, with the members'
/// parts indexing packed functions, through a nested EXCEPT path too, and deciding IFs and
/// CASEs; an error in the body stops the run at the state and action where TLC stops,
/// whether a member raises it or every member does. Each verdict and count is TLC's
/// (specs/regress/manifest.json), on one worker and on four
#[test]
fn interned_action_exists_follows_tlc() {
    for (cfg, action) in INTERNED_ACTIONS {
        let (spec, cfg_path, result, want) = regress_verdict(cfg);
        for threads in ["1", "4"] {
            let out = run_without_toolchain(&[
                "check",
                &spec,
                &cfg_path,
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                threads,
                "--json",
            ]);
            let v = json(&out);
            let tag = format!("{cfg} {threads}");
            assert_eq!(v["cpu_backend"], "jit", "{tag}: {v}");
            let Some(action) = action else {
                assert_tlc_verdict(&tag, &out, &v, &result, want);
                continue;
            };
            assert_eq!(result, "evaluation error", "{tag}");
            // TLC's exit for an error computing a successor, after Init and one Grow
            assert_eq!(out.status.code(), Some(75), "{tag}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{tag}: {v}");
            assert_eq!(v["error"]["action"], action, "{tag}: {v}");
            let steps: Vec<&str> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["action"].as_str().expect("an action"))
                .collect();
            assert_eq!(steps, ["Initial predicate", "Grow"], "{tag}: {v}");
        }
    }
    // a body that forks at a member still walks the members in TLC's order: 49 distinct states
    // of 80 generated, depth 8
    let out = run_without_toolchain(&[
        "check",
        "tests/specs/InternActionFork.tla",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (49, 80, 8), "{v}");
}

/// The rustc runner gives the JIT's answers of [`interned_action_exists_follows_tlc`]
#[test]
fn interned_action_exists_follows_tlc_on_rustc() {
    for (cfg, action) in INTERNED_ACTIONS {
        let (spec, cfg_path, result, want) = regress_verdict(cfg);
        for backend in harness::active_backends(&["rustc"]) {
            let out = run(&[
                "check",
                &spec,
                &cfg_path,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            if let Some(action) = action {
                assert_eq!(out.status.code(), Some(75), "{cfg} {backend}: {v}");
                assert_eq!(
                    v["error"]["kind"], "next_evaluation",
                    "{cfg} {backend}: {v}"
                );
                assert_eq!(v["error"]["action"], action, "{cfg} {backend}: {v}");
            } else {
                assert_tlc_verdict(&format!("{cfg} {backend}"), &out, &v, &result, want);
            }
        }
    }
}

/// TLC asks whether what a bound ranges over is a set before it takes a member, and no compiled
/// backend may take an integer for an empty one or for a value without room
#[test]
fn a_bound_over_no_set_fails_as_in_tlc() {
    let tmp = tempfile::tempdir().unwrap();
    for (i, inv) in [
        "\\E q \\in m[1] : q = 1",
        "\\A q \\in m[1] : q < 3",
        "~ \\E k \\in {}, q \\in m[1] : q = 1",
        "~ \\E q \\in m[1], k \\in {} : q = 1",
        "(CHOOSE q \\in m[1] : q >= 1) = 1",
        "{q \\in m[1] : q > 5} = {}",
        "{q + 1 : q \\in m[1]} # {}",
        "m[1] \\subseteq {1, 2}",
    ]
    .into_iter()
    .enumerate()
    {
        let spec = tmp.path().join(format!("NoSet{i}.tla"));
        let body = format!(
            "---- MODULE NoSet{i} ----\nEXTENDS Integers, Sequences\nVARIABLES m, n\n\
             Init == m = <<{{1}}, TRUE>> /\\ n = 0\n\
             Next == n < 2 /\\ n' = n + 1\n\
             \x20       /\\ m' = IF n = 1 THEN <<7, TRUE, 0>> ELSE <<{{1, 2}}, FALSE>>\n\
             Inv == {inv}\n====\n"
        );
        std::fs::write(&spec, body).unwrap();
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
        for backend in ["jit", "interp"] {
            let path = spec.to_str().unwrap();
            let out = run(&["check", path, "--cpu", "--cpu-backend", backend, "--json"]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(76), "{inv} {backend}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{inv} {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().unwrap().len(),
                3,
                "{inv} {backend}: {v}"
            );
        }
    }
}

/// Regression tests for soundness edge cases in interned `\E` loops and sparse-bitset unions:
/// an empty later bound does not hide a non-set earlier bound (`InternActionBadDom` and
/// `InternActionBadDomTup`), an earlier member's invariant violation is reported before a
/// later member's guard error (`InternActionEarlyInv`), a packed record EXCEPT with an
/// arena-held key succeeds for strings (`InternActionRecKeyGood`) and stops with TLC's exit
/// 75 for an untyped model value (`InternActionRecKey`), and neither an invariant union nor a
/// set difference dropping out-of-universe members falsely overflows against a wide bitset
/// variable's universe (`SparseBitsetTransientUnion` and `SparseTupleTransientUnion`)
#[test]
fn interned_action_exists_and_sparse_union_edge_cases_match_tlc() {
    for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
        // Non-set first bound (arena int or tuple) before an empty bound -> exit 75
        for cfg in [
            "tests/specs/InternActionBadDom.cfg",
            "tests/specs/InternActionBadDomTup.cfg",
        ] {
            let out = run(&[
                "check",
                "tests/specs/InternActionBadDom.tla",
                cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{cfg} {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "next_evaluation",
                "{cfg} {backend}: {v}"
            );
        }

        // Earlier member violates Inv before later member raises index error (exit 12)
        let out = run(&[
            "check",
            "tests/specs/InternActionEarlyInv.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "EarlyInv {backend}: {v}");
        assert_eq!(v["result"], "violation", "EarlyInv {backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "EarlyInv {backend}: {v}");

        // Untyped model value arena key on packed record EXCEPT -> exit 75;
        // valid string arena key on packed record EXCEPT -> TLC counts (9, 9, 4)
        let out = run(&[
            "check",
            "tests/specs/InternActionRecKey.tla",
            "tests/specs/InternActionRecKey.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "RecKeyBad {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "next_evaluation",
            "RecKeyBad {backend}: {v}"
        );
        assert_eq!(
            v["error"]["message"], "Attempted to access record by a non-string argument: mv",
            "RecKeyBad {backend}: {v}"
        );
        assert_eq!(counts(&v), (1, 1, 1), "RecKeyBad {backend}: {v}");

        let out = run(&[
            "check",
            "tests/specs/InternActionRecKey.tla",
            "tests/specs/InternActionRecKeyGood.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "RecKeyGood {backend}: {v}");
        assert_eq!(counts(&v), (34, 34, 6), "RecKeyGood {backend}: {v}");

        // Transient wide-bitset \cup sparse singleton (in Inv and in `\`) succeeds, where the
        // difference leaves a set that never has a member
        for name in ["SparseBitsetTransientUnion", "SparseTupleTransientUnion"] {
            let out = run(&[
                "check",
                &format!("tests/specs/{name}.tla"),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{name} {backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{name} {backend}: {v}");
        }
    }
}

/// Every interned regress model checks with no Rust toolchain, as `--cpu-backend cranelift`
/// and as the default backend's choice, on one worker and on four that share the arena: each
/// verdict and count is TLC's (specs/regress/manifest.json). Asked for by name, the JIT stops
/// without an answer on the few it cannot compile, which the default leaves to the interpreter
#[test]
fn interned_specs_check_on_cranelift_without_a_rust_toolchain() {
    let models = [
        "InternActionExists",
        "InternActionNest",
        "InternActionRecords",
        "InternChooseStrings",
        "InternDomainKinds",
        "InternFunDomain",
        "InternLazyDomain",
        "InternLazyKind",
        "InternLazyProduct",
        "InternLoopBool",
        "InternLoopEffects",
        "InternLoopOrder",
        "InternModelNat",
        "InternNewNames",
        "InternProdStop",
        "InternRecFieldOrder",
        "InternRecFieldOrderRev",
        "InternSetOfSets",
        "InternSetOfSetsTrace",
        "InternShapes",
        "InternSkippedMemo",
        "InternSkippedMemoNest",
        "InternSkippedNames",
        "InternSymSeqs",
        "InternSymSeqsTrace",
        "InternTemps",
        "InternTupleBind",
        "EmptyFunApply",
        "KeySubset",
        "KeyTyped",
        "RecAgeBound",
        "RecShapeWiden",
        "SetMapCard",
        "TupleToSeq",
        "InternLive",
        "InternLiveFail",
        "InternLiveConstraint",
        "InternLivePost",
        "InternLiveDeadlock",
        "InternLivePruned",
        "InternEnabledSome",
        "InternEnabledNone",
        "InternEnabledOr",
        "InternEnabledStay",
        "InternEnabledStrong",
        "InternEnabledWeak",
        "InternEnabledMerge",
        "InternEnabledMergeSF",
    ];
    // the JIT's own refusals, by the kind of error, what it says and its reason. The order of two
    // strings the search made is asked for only once the run has made them
    let new_names = ("runner", "compared strings first made during search");
    let left_to_the_interpreter = [
        ("InternNewNames", new_names, "unsettled"),
        ("InternSkippedNames", new_names, "unsettled"),
        (
            "InternLoopEffects",
            ("generation", "unsupported effect: "),
            "unsupported",
        ),
    ];
    for name in models {
        let declined = (left_to_the_interpreter.iter())
            .find(|(n, ..)| *n == name)
            .map(|(_, why, reason)| (*why, *reason));
        let (spec, cfg, result, want) = regress_verdict(name);
        for (backend, threads) in [("cranelift", "1"), ("auto", "4")] {
            let out = run_without_toolchain(&[
                "check",
                &spec,
                &cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                threads,
                "--json",
            ]);
            let v = json(&out);
            let tag = format!("{name} {backend} {threads}");
            if let Some((why, reason)) = declined
                && backend == "cranelift"
            {
                assert_stopped(&tag, &out, &v, why);
                assert_eq!(v["error"]["reason"], reason, "{tag}: {v}");
                continue;
            }
            let ran = if declined.is_some() { "interp" } else { "jit" };
            assert_eq!(v["cpu_backend"], ran, "{tag}: {v}");
            assert_tlc_verdict(&tag, &out, &v, &result, want);
        }
    }
}

/// Nested sequences under SYMMETRY and interned values on the Cranelift JIT: a trace decodes
/// exactly as the interpreter's and the rustc runner's do, and a checkpoint saves the arena, so
/// a search paused on either backend recovers on the JIT with no Rust toolchain and reads the
/// same handles
#[test]
fn interned_traces_and_checkpoints_match_on_cranelift_and_rustc() {
    let spec = "specs/regress/InternSymSeqs.tla";
    let trace_cfg = "specs/regress/InternSymSeqsTrace.cfg";
    let jit = |spec: &str, cfg: &str, extra: &[&str]| {
        let out = run_without_toolchain(
            &[
                &[
                    "check",
                    spec,
                    cfg,
                    "--cpu",
                    "--cpu-backend",
                    "cranelift",
                    "--json",
                ][..],
                extra,
            ]
            .concat(),
        );
        let v = json(&out);
        assert_eq!(v["cpu_backend"], "jit", "{v}");
        (out, v)
    };
    let others = harness::active_backends(&["interp", "rustc"]);
    let trace = |spec: &str, cfg: &str, backend: &str| {
        let v = json(&run(&[
            "check",
            spec,
            cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]));
        assert_eq!(v["cpu_backend"], backend, "{v}");
        v["trace"].clone()
    };
    let (out, v) = jit(spec, trace_cfg, &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Short", "{v}");
    for backend in &others {
        assert_eq!(
            v["trace"],
            trace(spec, trace_cfg, backend),
            "{backend}: {v}"
        );
    }
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(4), "{v}");

    // --continue reports every violation, each with its shortest trace
    let (out, v) = jit(spec, trace_cfg, &["--continue"]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(counts(&v), (115, 223, 8), "{v}");

    // a paused search saves the JIT's arena beside the frontier; one the rustc runner paused
    // saves its own, which the JIT installs before it first interns a value
    // TLC: InternActionNest passes, and PrunedSeqMaps' Inv fails on its third state
    let pruned: Vec<Value> = others
        .iter()
        .map(|backend| {
            trace(
                "tests/specs/PrunedSeqMaps.tla",
                "tests/specs/PrunedSeqMaps.cfg",
                backend,
            )
        })
        .collect();
    for (name, model, pauser, pause) in harness::active_rows(
        [
            (
                "cranelift-ckpt-nest",
                "specs/regress/InternActionNest",
                "cranelift",
                "2",
            ),
            (
                "cranelift-ckpt-trace",
                "tests/specs/PrunedSeqMaps",
                "cranelift",
                "1",
            ),
            (
                "cranelift-ckpt-from-rustc",
                "tests/specs/PrunedSeqMaps",
                "rustc",
                "1",
            ),
        ],
        |row| row.2,
    ) {
        let spec = &format!("{model}.tla")[..];
        let cfg = &format!("{model}.cfg")[..];
        let dir = fresh_dir(name);
        let d = dir.to_str().expect("utf-8");
        let mut cmd = warpspec(&[
            "check",
            spec,
            cfg,
            "--cpu",
            "--cpu-backend",
            pauser,
            "--json",
            "--checkpoint",
            d,
            "--checkpoint-interval",
            "0",
        ]);
        if pauser == "cranelift" {
            cmd.env("CARGO", "/nonexistent")
                .env("RUSTC", "/nonexistent");
        }
        let paused = cmd
            .env("TLAGPU_PAUSE_AT_DEPTH", pause)
            .output()
            .expect("run warpspec");
        let pv = json(&paused);
        assert_eq!(paused.status.code(), Some(3), "{name}: {pv}");
        let manifest: Value = serde_json::from_str(
            &std::fs::read_to_string(dir.join("manifest.json")).expect("manifest"),
        )
        .expect("manifest JSON");
        let data = dir.join(manifest["data"].as_str().expect("data dir"));
        let arena = std::fs::metadata(data.join("arena.bin")).expect("arena.bin");
        assert_eq!(
            manifest["intern"]["bytes"].as_u64(),
            Some(arena.len()),
            "{name}"
        );

        let (done, v) = jit(spec, cfg, &["--recover", d]);
        if name != "cranelift-ckpt-nest" {
            assert_eq!(done.status.code(), Some(12), "{name}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{name}: {v}");
            for trace in &pruned {
                assert_eq!(v["trace"], *trace, "{name}: {v}");
            }
            assert_eq!(
                v["trace"][2]["tla"]["s"], "<<[a |-> 0], [a |-> 1, b |-> 1]>>",
                "{v}"
            );
        } else {
            assert_eq!(done.status.code(), Some(0), "{name}: {v}");
            assert_eq!(v["checkpoint"]["recovered_depth"], 2, "{name}: {v}");
            assert_eq!(counts(&v), (158, 727, 8), "{name}: {v}");
        }
    }
}

/// The liveness pass and the simulator over a variable that holds sequences of sequences, with
/// no Rust toolchain: the verdicts, the lasso and the POSTCONDITION's failure under simulation
/// are TLC's. The JIT makes each search, and leaves a walk that checks PROPERTIES to the
/// interpreter
#[test]
fn interned_liveness_and_simulation_run_on_cranelift() {
    let spec = "specs/regress/InternLive.tla";
    let check_on = |backend: &str, cfg: &str, extra: &[&str]| {
        let out = run_without_toolchain(
            &[
                &[
                    "check",
                    spec,
                    cfg,
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ][..],
                extra,
            ]
            .concat(),
        );
        let v = json(&out);
        (out, v)
    };
    let check = |cfg: &str, extra: &[&str]| {
        let (out, v) = check_on("cranelift", cfg, extra);
        assert_eq!(v["cpu_backend"], "jit", "{cfg}: {v}");
        (out, v)
    };
    let walk = ["--simulate", "--seed", "1", "--depth", "20"];
    // TLC: NeverFull fails on the lasso Init, Grow, Grow, Grow, back to Init by Drain
    let lasso = |v: &Value| -> Vec<String> {
        let cycle = v["lasso_trace"]["cycle"].as_array().expect("a lasso cycle");
        cycle
            .iter()
            .map(|s| s["tla"]["q"].as_str().expect("q").to_string())
            .chain([v["lasso_trace"]["back_to"]["action"].to_string()])
            .collect()
    };
    let want = [
        "<<>>",
        "<<<<>>>>",
        "<<<<>>, <<1>>>>",
        "<<<<>>, <<1>>, <<1, 2>>>>",
        "\"Drain\"",
    ];
    let (out, v) = check("specs/regress/InternLiveFail.cfg", &[]);
    assert_eq!(out.status.code(), Some(13), "{v}");
    assert_eq!(lasso(&v), want, "{v}");

    // a simulation cannot report a joint temporal violation as a single failed property
    let (out, v) = check_on("auto", "specs/regress/InternLive.cfg", &walk);
    let why = ("generation", "needs TLC’s joint violation report");
    assert_stopped("InternLive --simulate", &out, &v, why);
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");

    for cfg in [
        "tests/specs/InternLiveSingle.cfg",
        "specs/regress/InternLiveFail.cfg",
    ] {
        let (out, v) = check_on("cranelift", cfg, &walk);
        let why = ("generation", "this walk requires the interpreter");
        assert_stopped(cfg, &out, &v, why);
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        let (out, v) = check_on("auto", cfg, &walk);
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        if cfg == "tests/specs/InternLiveSingle.cfg" {
            assert_eq!(out.status.code(), Some(0), "{v}");
        } else {
            assert_eq!(out.status.code(), Some(13), "{v}");
            assert_eq!(v["violation"]["property"], "NeverFull", "{v}");
            assert_eq!(lasso(&v), want, "{v}");
        }
    }

    // TLC's simulator counts no distinct states, so the POSTCONDITION that reads them fails
    let (out, v) = check("specs/regress/InternLivePost.cfg", &walk);
    assert_eq!(out.status.code(), Some(10), "{v}");

    // the CONSTRAINT prunes the state that fails the invariant, whose trace prints as TLC
    // prints it
    let (out, v) = check("specs/regress/InternLivePruned.cfg", &[]);
    assert_eq!(out.status.code(), Some(12), "{v}");
    let qs: Vec<&str> = v["trace"]
        .as_array()
        .expect("a trace")
        .iter()
        .map(|s| s["tla"]["q"].as_str().expect("q"))
        .collect();
    assert_eq!(qs, want[..4], "{v}");
    // the interpreter and the rustc runner's generated decoders print the same trace
    for backend in harness::active_backends(&["interp", "rustc"]) {
        let other = run(&[
            "check",
            spec,
            "specs/regress/InternLivePruned.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        assert_eq!(other.status.code(), Some(12), "{}", stdout(&other));
        assert_eq!(json(&other)["trace"], v["trace"], "{v}");
    }

    // the deadlock TLC reports, which --no-deadlock waives
    let (out, v) = check("specs/regress/InternLiveDeadlock.cfg", &["--no-deadlock"]);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (4, 4, 4), "{v}");
}

/// The corpus models whose variables hold sets of sets (SlidingPuzzles) and sets built from
/// packed ones (SDP_Verification) check to TLC's verdicts on the JIT, with no Rust toolchain.
/// The SDP models hold longer sequences than the JIT leaves room for unasked: the default
/// check then answers them on the interpreter
#[test]
fn interned_corpus_models_check_without_a_rust_toolchain() {
    let sdp = "corpus/examples/specifications/SDP_Verification";
    for (spec, cfg, extra, code, want, room) in [
        (
            "corpus/examples/specifications/SlidingPuzzles/SlidingPuzzles.tla".to_string(),
            "corpus/examples/specifications/SlidingPuzzles/SlidingPuzzles.cfg".to_string(),
            &[][..],
            12,
            "KlotskiGoal",
            &[][..],
        ),
        (
            format!("{sdp}/SDP_Attack_Spec/MC.tla"),
            format!("{sdp}/SDP_Attack_Spec/MC.cfg"),
            &[][..],
            12,
            "DataAccessSafeLaw",
            &["--seq-words", "4"][..],
        ),
        (
            format!("{sdp}/SDP_Attack_New_Solution_Spec/MC.tla"),
            format!("{sdp}/SDP_Attack_New_Solution_Spec/MC.cfg"),
            &["--int-bits", "16"][..],
            0,
            "",
            &["--seq-words", "8"][..],
        ),
    ] {
        let check = |backend: &str, room: &[&str]| {
            let base = ["check", &spec[..], &cfg[..], "--cpu", "--json"];
            let out = run_without_toolchain(
                &[&base[..], &["--cpu-backend", backend], extra, room].concat(),
            );
            let v = json(&out);
            (out, v)
        };
        let answers = |(out, v): (Output, Value), by: &str| {
            assert_eq!(v["cpu_backend"], by, "{spec}: {v}");
            assert_eq!(out.status.code(), Some(code), "{spec}: {v}");
            if code == 0 {
                assert_eq!(counts(&v), (2881, 6826, 21), "{spec}: {v}");
            } else {
                assert_eq!(v["violation"]["property"], want, "{spec}: {v}");
                // TLC's counterexamples: 117 states to the solved puzzle, 11 to the data access
                let n = if want == "KlotskiGoal" { 117 } else { 11 };
                assert_eq!(v["trace"].as_array().map(Vec::len), Some(n), "{spec}: {v}");
            }
        };
        if !room.is_empty() {
            answers(check("cranelift", room), "jit");
            answers(check("auto", &[]), "interp");
            continue;
        }
        for backend in ["cranelift", "auto"] {
            let (out, v) = check(backend, &[]);
            // TLC's counts where it stops at the solved puzzle
            let met = ["generated", "distinct", "depth"].map(|n| v["compiled_bfs"][n].as_u64());
            assert_eq!(met, [81_561, 24_005, 117].map(Some), "{spec}: {v}");
            answers((out, v), "jit");
        }
    }
}

/// --coverage and --dump-dot over interned states print the same on the Cranelift JIT as on
/// the rustc runner
#[test]
fn interned_coverage_and_state_graph_match_on_cranelift_and_rustc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut dumps = Vec::new();
    for backend in crate::harness::active_backends(&["cranelift", "rustc"]) {
        let dot = dir.path().join(format!("{backend}.dot"));
        let args = [
            "check",
            "specs/regress/InternShapes.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--coverage",
            "--dump-dot",
            dot.to_str().expect("utf-8"),
        ];
        let out = if backend == "cranelift" {
            run_without_toolchain(&args)
        } else {
            run(&args)
        };
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        let text = stdout(&out);
        let coverage: Vec<String> = text
            .lines()
            .filter(|l| l.starts_with("  <"))
            .map(str::to_string)
            .collect();
        assert_eq!(
            coverage,
            [
                "  <Init line 8, col 1 to line 8, col 4 of module InternShapes>: 1:1",
                "  <Grow line 11, col 1 to line 11, col 4 of module InternShapes>: 66:66",
                "  <Prune line 15, col 1 to line 15, col 5 of module InternShapes>: 40:85",
            ],
            "{backend}"
        );
        // the graph holds the states and steps the coverage counts
        let dump = std::fs::read_to_string(&dot).expect("the dot file");
        let graph = parse_dot(&dump);
        assert_eq!(graph.states.len(), 107, "{backend}: {dump}");
        assert_eq!(graph.initial.len(), 1, "{backend}: {dump}");
        for (action, steps) in [("Grow", 66), ("Prune", 85)] {
            let taken = graph.edges.iter().filter(|(_, _, a)| a == action).count();
            assert_eq!(taken, steps, "{backend} {action}: {dump}");
        }
        dumps.push(dump);
    }
    assert!(dumps.iter().all(|dump| *dump == dumps[0]), "{dumps:?}");
}

/// An interned model stays off the GPU: the report names the variable and where the spec
/// declares it, no GPU module compiles from it, and the default backend checks it on the CPU
#[cfg(not(all(target_os = "macos", feature = "metal")))]
#[test]
fn interned_values_keep_a_model_on_the_cpu() {
    use cuda_fixture::pipeline::Fixture;
    use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget};

    let spec = [
        "specs/regress/InternActionNest.tla",
        "specs/regress/InternActionNest.cfg",
    ];
    let v = gpu_report(spec[0], spec[1]);
    let b = &v["blockers"][0];
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(b["kind"], "interned_handle", "{v}");
    assert_eq!(
        b["subject"],
        serde_json::json!({"kind": "variable", "name": "msgs"}),
        "{v}"
    );
    assert_eq!(
        (&b["location"]["line"], &b["location"]["column"]),
        (&6.into(), &11.into()),
        "{v}"
    );
    let gpu = Fixture::load("InternActionNest", &source(spec[0]), &source(spec[1]))
        .expect("the spec starts")
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            CompileOptions::default(),
        );
    let why = gpu.expect_err("no GPU module").to_string();
    let handle = "variable `msgs` holds handles into the interned-value arena";
    assert!(why.contains(handle), "{why}");

    // no device is visible, so the check can only pass on the CPU
    let args = ["check", spec[0], spec[1], "--json"];
    let default_check = |extra: &[&str]| {
        let out = warpspec(&[&args[..], extra].concat())
            .env("CUDA_VISIBLE_DEVICES", "")
            .env_remove("WARPSPEC_CUDA_BACKEND")
            .env_remove("WARPSPEC_NO_GPU")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(counts(&v), (158, 727, 8), "{v}");
        v
    };
    // a model this small finishes on the tier-0 interpreter before any GPU is considered
    let v = default_check(&["--cpu-backend", AUTO_COLD]);
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    // with tier 0 off the check asks for a GPU, says why it has none and compiles for the CPU
    let v = default_check(&[]);
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
}

/// The `--gpu-report --json` object of `spec` and `cfg`, on a machine with no usable GPU
fn gpu_report(spec: &str, cfg: &str) -> Value {
    let out = warpspec(&["check", spec, cfg, "--gpu-report", "--json"])
        .env("WARPSPEC_NO_GPU", "1")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{spec} {cfg}: {v}");
    assert_eq!(v["kind"], "gpu_report", "{spec} {cfg}: {v}");
    v
}

/// Nested sequences the compiler can pack leave a model on the GPU, and ones it cannot name
/// what keeps the model off it
#[test]
fn interned_values_report_their_gpu_blockers() {
    // `q` holds sequences of sequences that pack without the interned-value arena
    let v = gpu_report(
        "specs/regress/InternSymSeqs.tla",
        "specs/regress/InternSymSeqs.cfg",
    );
    assert_eq!(v["eligible"], true, "{v}");
    assert_eq!(v["blockers"], serde_json::json!([]), "{v}");

    // a variable the arena holds is named with its place
    let v = gpu_report(
        "tests/specs/GpuReportBlocked.tla",
        "tests/specs/GpuReportBlocked.cfg",
    );
    let b = &v["blockers"][0];
    assert_eq!(v["eligible"], false, "{v}");
    assert_eq!(b["kind"], "interned_handle", "{v}");
    assert_eq!(b["subject"]["kind"], "variable", "{v}");
    assert_eq!(b["subject"]["name"], "q", "{v}");
    assert_eq!(b["location"]["line"], 7, "{v}");
    assert_eq!(b["location"]["column"], 10, "{v}");
}

/// Starts `cmd` with SIGINT, SIGQUIT, SIGHUP and SIGTERM at their defaults and with no core
/// dump: a shell without job control, such as a background task's, starts commands with some
/// of them ignored, which warpspec keeps, so a signal a test sends would never arrive, and
/// SIGQUIT's default dumps core, which the test has no use for
#[cfg(unix)]
fn default_signals(cmd: &mut Command) {
    use std::os::unix::process::CommandExt;
    // SAFETY: signal and setrlimit are plain system calls, safe between fork and exec
    unsafe {
        cmd.pre_exec(|| {
            for sig in [libc::SIGINT, libc::SIGQUIT, libc::SIGHUP, libc::SIGTERM] {
                libc::signal(sig, libc::SIG_DFL);
            }
            let none = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            libc::setrlimit(libc::RLIMIT_CORE, &none);
            Ok(())
        });
    }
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
        default_signals(&mut cmd);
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
            v["checkpoint"]["depth"].as_u64().is_some_and(|d| d < 59),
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
            "tests/specs/Jugs.tla",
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
        "tests/specs/Jugs.tla",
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
        "tests/specs/Jugs.tla",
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
        "tests/specs/Countdown.tla",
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

/// TLC's simulator checks every successor, a pruned one too, before it calls a state whose
/// successors the CONSTRAINT all prunes deadlocked: a pruned successor that fails an invariant
/// is the failure, and only when none fails is the state a deadlock. The search, as TLC's, calls
/// no such state deadlocked
#[test]
fn simulate_checks_pruned_successors_before_a_deadlock() {
    let xs = |v: &Value| -> Vec<Option<u64>> {
        v["trace"]
            .as_array()
            .expect("the behavior's states")
            .iter()
            .map(|s| s["vars"]["x"].as_u64())
            .collect()
    };
    let sim = |cfg: &str| {
        run(&[
            "check",
            "tests/specs/SimAllPruned.tla",
            cfg,
            "--simulate",
            "--seed",
            "1",
            "--cpu",
            "--json",
        ])
    };
    let out = sim("tests/specs/SimAllPruned.cfg");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(xs(&v), [Some(0), Some(1)], "{v}");
    assert_eq!(v["trace"][1]["pruned"], true, "{v}");

    let out = sim("tests/specs/SimAllPrunedDead.cfg");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(11), "{v}");
    assert_eq!(v["result"], "deadlock", "{v}");
    assert_eq!(xs(&v), [Some(0)], "{v}");

    let out = run(&[
        "check",
        "tests/specs/SimAllPruned.tla",
        "tests/specs/SimAllPrunedDead.cfg",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
}

/// A pruned successor's sequence one element past Cap's cap is stored whole, so the check
/// passes as TLC does, with 1 distinct state of 2 generated. Wide elements leave the default
/// room too small for the 13th. Its bound is proven, so the check gives it the room it needs,
/// with and without widening
#[test]
fn a_pruned_successor_past_its_cap_passes() {
    for mode in [&[][..], &["--compact", "1024"], &["--dfid", "4"]] {
        for spec in ["PrunedTruncated", "PrunedTruncatedWide"] {
            for widen in [&["--no-auto-widen"][..], &[]] {
                let path = format!("tests/specs/{spec}.tla");
                let args = [&["check", path.as_str(), "--cpu", "--json"], mode, widen].concat();
                let out = run(&args);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(0), "{args:?}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{args:?}: {v}");
            }
        }
    }
}

// TLC prunes by CONSTRAINT before it evaluates ACTION_CONSTRAINT or packs
// the successor, so neither may stop a run on a state the constraint prunes
#[test]
fn a_state_constraint_prunes_before_later_successor_checks() {
    for (spec, last) in [("ConstraintOrder", 1), ("ConstraintOutOfRange", 9999)] {
        for mode in [&[][..], &["--compact", "1024"], &["--dfid", "4"]] {
            let out = run(&[
                &[
                    "check",
                    &format!("tests/specs/{spec}.tla"),
                    "--cpu",
                    "--json",
                ][..],
                mode,
            ]
            .concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{spec} {mode:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{spec} {mode:?}: {v}");
            let xs: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].as_u64())
                .collect();
            assert_eq!(xs, [Some(0), Some(last)], "{spec} {mode:?}: {v}");
            assert_eq!(v["trace"][1]["pruned"], true, "{spec} {mode:?}: {v}");
        }
    }
    // a conjunct that prunes the successor keeps TLC from evaluating the failing one after it
    let out = run(&[
        "check",
        "tests/specs/ConstraintGuardOrder.tla",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");
    assert_eq!(v["stats"]["generated"], 2, "{v}");
}

// TLC reports TypeOK on GuardCutDirect and GuardCutMemo (exit 12, a trace of 2 states) and
// passes GuardCutUnread. The guard reads a 13-element sequence past the 12 its variable holds,
// so a check that cut it short would pass the first two
#[test]
fn a_guard_reading_a_value_past_its_variables_cap_follows_tlc() {
    for (cfg, property) in [
        ("Direct", Some("TypeOK")),
        ("Memo", Some("TypeOK")),
        ("Unread", None),
    ] {
        let path = format!("tests/specs/GuardCut{cfg}.cfg");
        for extra in [&["--no-auto-widen"][..], &[]] {
            let out = run(&[
                &[
                    "check",
                    "tests/specs/GuardCut.tla",
                    &path,
                    "--cpu",
                    "--json",
                ][..],
                extra,
            ]
            .concat());
            let v = json(&out);
            let what = format!("{cfg} {extra:?}");
            let Some(property) = property else {
                assert_eq!(out.status.code(), Some(0), "{what}: {v}");
                assert_eq!(v["result"], "ok", "{what}: {v}");
                assert_eq!(counts(&v), (1, 1, 1), "{what}: {v}");
                continue;
            };
            assert_eq!(out.status.code(), Some(12), "{what}: {v}");
            assert_eq!(v["violation"]["property"], property, "{what}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{what}: {v}");
            assert_eq!(trace[1]["action"], cfg, "{what}: {v}");
            assert_eq!(trace[1]["tla"]["x"], "1", "{what}: {v}");
        }
    }
}

/// An Append past its operand's CONSTRAINT cap prunes only a successor that stores it back
/// under that cap: stored into a variable that holds more, it is kept, as TLC keeps it
#[test]
fn an_append_stored_past_its_operands_cap_keeps_the_successor() {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/PrunedAppendWide.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        // TLC: deadlock after Grow, with t = s \o <<6>>
        assert_eq!(out.status.code(), Some(11), "{backend}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{backend}: {v}");
        assert_eq!(trace[1]["action"], "Grow", "{backend}: {v}");
        let t = trace[1]["vars"]["t"].as_array().expect("t");
        assert_eq!(t.len(), 26, "{backend}: {v}");
        assert_eq!(t[25], 6, "{backend}: {v}");
    }
}

// TLC keeps the 13th element an Append puts past the sequence's 12, and Inv fails on that
// successor in every cfg (2 states generated, 1 distinct). A folded guard or IF must not drop
// the successor (Fold, FoldLet, FoldParam, FoldIf), nor a CONSTRAINT prune it before its checks
// read the whole value (Prune, and Reuse, whose ACTION_CONSTRAINT stages the same Append)
#[test]
fn an_append_past_the_cap_reaches_the_invariant_through_a_fold_or_a_prune() {
    for (next, x) in [
        ("Fold", "0"),
        ("Prune", "1"),
        ("FoldLet", "0"),
        ("FoldParam", "0"),
        ("FoldIf", "0"),
        ("Reuse", "1"),
    ] {
        let cfg = format!("tests/specs/AppendCut{next}.cfg");
        for extra in [&["--no-auto-widen"][..], &[]] {
            let out = run(&[
                &[
                    "check",
                    "tests/specs/AppendCut.tla",
                    &cfg,
                    "--cpu",
                    "--json",
                ][..],
                extra,
            ]
            .concat());
            let v = json(&out);
            let what = format!("{next} {extra:?}");
            assert_eq!(out.status.code(), Some(12), "{what}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{what}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{what}: {v}");
            assert_eq!(trace[1]["action"], next, "{what}: {v}");
            assert_eq!(trace[1]["tla"]["x"], x, "{what}: {v}");
            assert_eq!(
                trace[1]["tla"]["s"], "<<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>>",
                "{what}: {v}"
            );
        }
    }
}

// TLC evaluates CONSTRAINTs, then ACTION_CONSTRAINTs, then the invariants of a pruned state,
// each in the cfg's order and stopping at the first that is false; an error a later one
// would raise must not stop the run (TLC passes the first two, with 1 distinct state out of
// 3 and 2 generated, and reports First on the third)
#[test]
fn constraints_and_invariants_stop_in_tlc_order() {
    let check = |spec: &str, cfg: &str| {
        let out = run(&[
            "check",
            &format!("tests/specs/{spec}.tla"),
            &format!("tests/specs/{cfg}.cfg"),
            "--cpu",
            "--json",
        ]);
        (out.status.code(), json(&out))
    };
    let (code, v) = check("ConstraintsInOrder", "ConstraintsInOrder");
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(
        (&v["stats"]["distinct"], &v["stats"]["generated"]),
        (&1.into(), &3.into()),
        "{v}"
    );
    for next in ["Jump", "Step"] {
        let (code, v) = check(
            "ActionConstraintsInOrder",
            &format!("ActionConstraintsInOrder{next}"),
        );
        assert_eq!(code, Some(0), "{next}: {v}");
        assert_eq!(
            (&v["stats"]["distinct"], &v["stats"]["generated"]),
            (&1.into(), &2.into()),
            "{next}: {v}"
        );
    }
    let (code, v) = check("InvariantsInOrder", "InvariantsInOrder");
    assert_eq!(code, Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "First", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{v}");
}

// a constant TRUE CONSTRAINT prunes nothing, so it must not block ENABLED
#[test]
fn a_vacuous_constraint_keeps_enabled_checkable() {
    let out = run(&["check", "tests/specs/VacuousKeep.tla", "--cpu", "--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");
}

/// TLC checks every temporal property on each walk: fairness makes all four hold (exit 0), and
/// without it the first walk fails (exit 13)
#[test]
fn random_walks_check_several_temporal_properties() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let cfg = |behavior: &str| {
        let path = dir.path().join(format!("{behavior}.cfg"));
        let text = format!(
            "CONSTANT N = 3\nSPECIFICATION {behavior}\nPROPERTIES ReachesN InfOftenZero ZeroLeadsToN Steps\n"
        );
        std::fs::write(&path, text).expect("a configuration");
        path.to_str().expect("a UTF-8 path").to_string()
    };
    for backend in ["auto", "cranelift"] {
        for walk in ["--simulate", "--generate"] {
            for (behavior, code, result) in [("Fair", 0, "ok"), ("Unfair", 13, "violation")] {
                let out = run(&[
                    "check",
                    "specs/regress/LiveCounter.tla",
                    &cfg(behavior),
                    walk,
                    "--num-traces",
                    "200",
                    "--depth",
                    "40",
                    "--seed",
                    "1",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--json",
                ]);
                let v = json(&out);
                let at = format!("{behavior} {walk} on {backend}: {v}");
                assert_eq!(out.status.code(), Some(code), "{at}");
                assert_eq!(v["result"], result, "{at}");
                if code == 0 {
                    assert_eq!(v["simulation"]["traces_completed"], 200, "{at}");
                    assert_eq!(v["simulation"]["states_generated"], 8001, "{at}");
                }
            }
        }
    }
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

/// `--simulate` checks each behavior it walks against the cfg's PROPERTIES as TLC's simulator
/// does, finding TLC's own counterexample from the same seed here: an action property on every
/// step, and a temporal one over the behavior with each of its states stuttering
#[test]
fn simulate_checks_each_behaviors_properties() {
    let sim = |cfg: &str, extra: &[&str]| {
        let cfg = format!("tests/specs/tlc/{cfg}.cfg");
        let args = [
            &[
                "check",
                "tests/specs/tlc/Counter.tla",
                &cfg,
                "--simulate",
                "--traces",
                "5",
                "--depth",
                "5",
                "--seed",
                "1",
                "--cpu",
            ][..],
            extra,
        ]
        .concat();
        run(&args)
    };
    let xs = |v: &Value| -> Vec<Value> {
        v.as_array()
            .expect("steps")
            .iter()
            .map(|s| s["vars"]["x"].clone())
            .collect()
    };

    // TLC 2026.12.01 with -simulate num=5 -depth 5 -seed 1 prints this trace too
    let out = sim("CounterActionProperty", &["--json"]);
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["kind"], "action", "{v}");
    assert_eq!(v["violation"]["property"], "Increases", "{v}");
    assert_eq!(xs(&v["trace"]), [0, 1, 2, 0], "{v}");
    let text = stdout(&sim("CounterActionProperty", &[]));
    assert!(
        text.contains(
            "Error: Action property Increases is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"
        ),
        "{text}"
    );

    // the failing behavior walks alone under --replay, to the same trace
    let failing = v["simulation"]["failing_trace"].as_u64().expect("failing");
    let replay = sim(
        "CounterActionProperty",
        &["--replay", &failing.to_string(), "--json"],
    );
    assert_eq!(replay.status.code(), Some(13), "{}", stdout(&replay));
    assert_eq!(json(&replay)["trace"], v["trace"]);

    // TLC's lasso: the initial state stuttering forever never reaches 5
    let out = sim("CounterLiveness", &["--json"]);
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["violation"]["kind"], "temporal", "{v}");
    assert_eq!(v["violation"]["property"], "ReachesFive", "{v}");
    let lasso = &v["lasso_trace"];
    assert_eq!(xs(&lasso["cycle"]), [0], "{v}");
    assert_eq!(lasso["back_to"]["action"], "Stuttering", "{v}");
    let text = stdout(&sim("CounterLiveness", &[]));
    assert!(
        text.contains("Error: Temporal property ReachesFive was violated."),
        "{text}"
    );
    assert!(text.contains("State 2: Stuttering"), "{text}");

    // every successor fails the action property and the CONSTRAINT prunes it: TLC checks the
    // property before it calls the state deadlocked
    let out = run(&[
        "check",
        "tests/specs/tlc/DeadPruned.tla",
        "--simulate",
        "--traces",
        "3",
        "--depth",
        "5",
        "--seed",
        "1",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["violation"]["kind"], "action", "{v}");
    assert_eq!(v["violation"]["property"], "Still", "{v}");
    assert_eq!(xs(&v["trace"]), [0, 1], "{v}");

    // --skip-liveness leaves the PROPERTIES unchecked, as before
    let skipped = sim("CounterLiveness", &["--skip-liveness", "--json"]);
    assert_eq!(skipped.status.code(), Some(0), "{}", stdout(&skipped));
}

/// TLC's simulator never checks an initial-state PROPERTY, so it passes this cfg (exit 0)
/// although its breadth-first search finds the property violated by `x = 0` (exit 13).
/// warpspec's simulation reports that violation rather than copying the missed one
#[test]
fn simulate_checks_initial_state_properties() {
    let args = [
        "check",
        "tests/specs/tlc/Counter.tla",
        "tests/specs/tlc/CounterInitProperty.cfg",
        "--simulate",
        "--traces",
        "5",
        "--depth",
        "5",
        "--seed",
        "1",
        "--cpu",
    ];
    let out = run(&[&args[..], &["--json"]].concat());
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["kind"], "initial", "{v}");
    assert_eq!(v["violation"]["property"], "StartsAtOne", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(1), "{v}");
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    assert_eq!(v["simulation"]["traces_completed"], 0, "{v}");
}

/// Fair behaviors satisfy every PROPERTY of the cfg, temporal and action alike
#[test]
fn simulate_passes_a_fair_spec_s_properties() {
    let out = run(&[
        "check",
        "tests/specs/tlc/LiveCounter.tla",
        "tests/specs/tlc/LiveCounterSingle.cfg",
        "--simulate",
        "--traces",
        "50",
        "--depth",
        "20",
        "--seed",
        "7",
        "--cpu",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["simulation"]["traces_completed"], 50, "{v}");
}

#[test]
fn simulate_refuses_search_only_flags() {
    let bfs_flag = run(&[
        "check",
        "tests/specs/Jugs.tla",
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
        "tests/specs/DeadlockOverflow.tla",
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
fn one_worker_under_a_view_stops_where_tlc_does_between_a_deadlock_and_a_view_error() {
    // the initial state other than Src deadlocks, and Src's successor has a view applied
    // outside its domain; TLC reports whichever it expands first, x = 0: 75 for Src = 0 (3
    // generated, 2 distinct) and 11 for Src = 1 (2 generated, 2 distinct). One worker under a
    // VIEW expands in TLC's order, so it stops there too, on the JIT and on tier 0
    for (src, code, result, totals) in [
        ("0", 75, "error", (2, 3, 1)),
        ("1", 11, "deadlock", (2, 2, 1)),
    ] {
        let cfg = format!("tests/specs/ViewDeadlock{src}.cfg");
        let args = [
            "check",
            "tests/specs/ViewDeadlock.tla",
            &cfg,
            "--cpu",
            "--threads",
            "1",
            "--json",
        ];
        for (engine, out) in [
            ("jit", run(&args)),
            ("tier 0", tier0(&args).output().expect("run warpspec")),
        ] {
            let v = json(&out);
            assert_eq!(out.status.code(), Some(code), "Src = {src} {engine}: {v}");
            assert_eq!(v["result"], result, "Src = {src} {engine}: {v}");
            assert_eq!(counts(&v), totals, "Src = {src} {engine}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 1, "Src = {src} {engine}: {v}");
            assert_eq!(trace[0]["vars"]["x"], 0, "Src = {src} {engine}: {v}");
        }
    }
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
    // TLC's simulator exits 255 for any error computing a successor
    assert_eq!(out.status.code(), Some(255), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "error");
    assert_eq!(v["error"]["kind"], "next_evaluation");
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
        text.contains(
            "Error: Evaluating the CONSTRAINT failed on the successor of state 1 that action Next built."
        ),
        "{text}"
    );

    // an error evaluating an invariant prints the behavior that leads to it; on an initial
    // state it is TLC's error computing initial states, which TLC's simulator exits 255 on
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
    assert_eq!(eval.status.code(), Some(255), "{text}");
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

    // GPU tools first on PATH that record any call and fail, and an arch that would otherwise
    // make a GPU build go ahead without probing a GPU. The directory sits in the target
    // directory, so the nested cargo build stays on its disk
    let dir = tempfile::tempdir_in(target()).expect("temp dir");
    let bin = dir.path().join("bin");
    std::fs::create_dir(&bin).expect("create bin");
    let calls = dir.path().join("gpu-calls");
    for tool in ["nvidia-smi", "nvcc"] {
        let script = bin.join(tool);
        let body = format!(
            "#!/bin/sh\necho {tool} \"$@\" >> '{}'\nexit 1\n",
            calls.display()
        );
        std::fs::write(&script, body).expect("write fake tool");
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
        cmd.env("WARPSPEC_TIER0", "off");
        cmd.args(["check", "tests/specs/Jugs.tla", "--json", "--no-trace"])
            .args(extra)
            .arg("--cache-dir")
            .arg(&cache)
            .current_dir(repo())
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
        assert_eq!(auto["gpu_ineligible"]["outcome"], "cpu_fallback", "{auto}");
    }

    assert!(
        !calls.exists(),
        "a GPU tool ran: {:?}",
        std::fs::read_to_string(&calls)
    );
    let gpu_files: Vec<_> = files_under(&cache)
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "ptx" || e == "cubin"))
        .collect();
    assert!(
        gpu_files.is_empty(),
        "GPU build files in the cache: {gpu_files:?}"
    );
}

/// The code of a model is reused while every input that shapes it is unchanged, and only then:
/// an edit to the spec, a module it reads or its cfg compiles the model again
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
            v["cache"]["hit"].as_bool().expect("hit"),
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
    // a module name that is no file, which nothing reads, changes nothing
    let stray = lib.join("Stray.TLA");
    std::fs::create_dir(&stray).expect("create a directory named like a module");
    assert_eq!(check_with(&lib_arg), (true, 5));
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

/// Startup evaluates the ASSUMEs once for every engine, so each prints TLC's text for a bag
/// difference and its domain, and stops where TLC cannot compare two of a bag's elements
#[test]
fn startup_prints_preserve_bag_differences() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("BagPrints.tla");
    std::fs::write(dir.path().join("BagPrints.cfg"), "INIT Init NEXT Next").unwrap();
    let prints = r#"ASSUME PrintT((1 :> 2) (-) (2 :> 3))
ASSUME PrintT(<<1, 2>> (-) <<1, 1>>)
ASSUME PrintT([k \in {"b", "a"} |-> 2] (-) [k \in {"a"} |-> 1])
ASSUME PrintT(DOMAIN ((1 :> 2) (-) (2 :> 3)))
ASSUME PrintT(<<(1 :> 2) (-) (2 :> 3)>>)
ASSUME PrintT(BagCardinality((1 :> 2) (-) (1 :> 1)))
ASSUME PrintT(Range((1 :> 2) (-) (2 :> 1)))"#;
    let clash = r#"ASSUME PrintT((1 :> 2) (-) ("a" :> 1))"#;
    for (assumptions, exit, lines) in [
        (
            prints,
            0,
            serde_json::json!([
                "<<2>>",
                "(2 :> 1)",
                "[a |-> 1, b |-> 2]",
                "{1}",
                "<<<<2>>>>",
                "1",
                "{2}"
            ]),
        ),
        (clash, 10, serde_json::json!([])),
    ] {
        std::fs::write(
            &spec,
            format!(
                "---- MODULE BagPrints ----\nEXTENDS Integers, TLC, Bags, Functions\nVARIABLE x\n\
             {assumptions}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
        )
        .unwrap();
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let out = run(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{backend}: {v}");
            assert_eq!(v["prints"], lines, "{backend}: {v}");
            if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
            }
        }
    }
}

#[test]
fn independent_evaluations_do_not_share_normalization() {
    let helper = r"---- MODULE Sub ----
EXTENDS TLC, Integers, FiniteSets, Functions
CONSTANT P
Norm == Cardinality({P, (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
Check == ~IsInjective(P)
Sort == Cardinality(P) = 2
Absent == [a |-> 1] \notin P
====";
    // a compiled graph can lose the order Java uses for IsInjective
    for (name, compiled_declines, body) in [
        (
            "FilterOrder",
            true,
            r"VARIABLES x, y
F == {g \in [{1} -> {(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)}] : TRUE}
Init == x = 1 /\ y = 0
Next == /\ \E g \in F : Cardinality({g[1], (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
        /\ \E h \in F : ~IsInjective(h[1])
        /\ UNCHANGED <<x, y>>",
        ),
        (
            "SubOrder",
            true,
            r"VARIABLE x
S == INSTANCE Sub WITH P <- (20 :> x @@ 30 :> 1 @@ 10 :> TRUE)
Init == x = 1
Next == S!Norm /\ S!Check /\ UNCHANGED x",
        ),
        (
            "SubMembers",
            false,
            r"VARIABLE x
S == INSTANCE Sub WITH P <- {<<x, 2>>, <<2, 3>>}
Init == x = 1
Next == S!Sort /\ S!Absent /\ UNCHANGED x",
        ),
    ] {
        let spec = format!(
            "---- MODULE {name} ----\nEXTENDS TLC, Integers, FiniteSets, Functions\n{body}\n====\n"
        );
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join(format!("{name}.tla"));
        std::fs::write(dir.path().join("Sub.tla"), helper).unwrap();
        std::fs::write(&path, spec).unwrap();
        std::fs::write(path.with_extension("cfg"), "INIT Init NEXT Next").unwrap();
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let out = run(&[
                "check",
                path.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            if compiled_declines && matches!(backend, "jit" | "rustc") {
                let at = format!("{name} {backend}: {v}");
                assert_eq!(out.status.code(), Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(out.status.code(), Some(0), "{name} {backend}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{name} {backend}: {v}");
            }
        }
    }
}

#[test]
fn prints_require_all_values_to_format_before_emitting_a_line() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Output.tla");
    std::fs::write(dir.path().join("Output.cfg"), "INIT Init NEXT Next").unwrap();
    for call in [r#"PrintT({1, "a"})"#, r#"IsFiniteSet(Print(1, {1, "a"}))"#] {
        for (assume, next, exit) in [
            (format!("ASSUME {call}"), "TRUE", 10),
            (String::new(), call, 75),
        ] {
            std::fs::write(
                &spec,
                format!(
                    "---- MODULE Output ----\nEXTENDS TLC, FiniteSets\nVARIABLE x\n\
                    {assume}\nInit == x = 0\nNext == {next} /\\ x' = x\n====\n"
                ),
            )
            .unwrap();
            let path = spec.to_str().unwrap();
            let base = ["check", path, "--cpu", "--threads", "1", "--json"];
            let answers = harness::active_rows(
                [
                    &["--cpu-backend", AUTO_COLD][..],
                    &["--cpu-backend", "interp"],
                    &["--cpu-backend", "jit"],
                    &["--cpu-backend", "rustc"],
                ],
                |flags| harness::selected(flags),
            );
            // an ASSUME is evaluated before a backend is chosen, while no compiled search prints
            // a set in Next
            let answers = if exit == 10 {
                &answers[..]
            } else {
                assert_compiled_declines(&[path], Decline::SetPrint, &[]);
                assert_compiled_declines(&[path, "--compact", "64"], Decline::SetPrint, &[]);
                &answers[..2]
            };
            for args in answers {
                let out = run(&[&base[..], args].concat());
                let v = json(&out);
                assert_eq!(out.status.code(), Some(exit), "{args:?} {call}: {v}");
                assert_eq!(v["prints"], serde_json::json!([]), "{args:?} {call}: {v}");
                if exit == 75 {
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{args:?}: {v}");
                    assert_eq!(counts(&v), (1, 1, 1), "{args:?} {call}: {v}");
                    let trace = v["trace"].as_array().expect("a trace");
                    assert_eq!(trace.len(), 1, "{args:?} {call}: {v}");
                    assert_eq!(trace[0]["vars"]["x"], 0, "{args:?} {call}: {v}");
                } else {
                    assert_eq!(v["error"]["kind"], "assumption", "{args:?}: {v}");
                    assert!(v["trace"].is_null(), "{args:?}: {v}");
                }
            }
        }
    }
}

#[test]
fn an_unprintable_assumption_cannot_pass_silently() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Output.tla");
    std::fs::write(dir.path().join("Output.cfg"), "INIT Init NEXT Next").unwrap();
    for call in ["PrintT(UNION 1)", "Print(UNION 1, TRUE)"] {
        std::fs::write(
            &spec,
            format!(
                "---- MODULE Output ----\nEXTENDS TLC\nVARIABLE x\nASSUME {call}\n\
                 Init == x = 0\nNext == UNCHANGED x\n====\n"
            ),
        )
        .unwrap();
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let out = run(&[
                "check",
                spec.to_str().unwrap(),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            // TLC raises an assumption error while formatting the union, and startup settles
            // the check before any backend is chosen
            assert_eq!(out.status.code(), Some(10), "{backend}: {v}");
            assert_eq!(v["result"], "error", "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "assumption", "{backend}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{backend}: {v}");
        }
    }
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
    assert_eq!(
        v["error"]["message"], "Assumption line 5, col 8 to line 5, col 12 of module Said is false",
        "{v}"
    );
    assert_eq!(v["prints"], serde_json::json!(["\"before\""]), "{v}");

    let out = check(&[]);
    assert_eq!(out.status.code(), Some(10));
    // on the same stream as a passing run's prints, as TLC does
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.lines().any(|l| l == "\"before\""), "{stdout}");
    // the record of what the writes replaced stays in warpspec's own scratch space
    let left: Vec<_> = std::fs::read_dir(dir.path())
        .expect("list the spec's directory")
        .map(|e| e.expect("entry").file_name())
        .collect();
    assert_eq!(left.len(), 2, "{left:?}");
}

#[test]
fn startup_and_runtime_writes_share_one_interpreter_run() {
    let dir = tempfile::tempdir().expect("temp dir");
    let write = |name: &str, text: &str| {
        std::fs::write(dir.path().join(name), text).expect("write spec file");
    };
    write(
        "Effects.tla",
        "---- MODULE Effects ----\nEXTENDS Naturals, TLC, Json\nVARIABLE x\n\
         ASSUME PrintT(<<\"mode\", TLCGet(\"config\").mode>>)\n\
         ASSUME JsonSerialize(\"out.json\", <<1, 2>>)\n\
         ASSUME JsonDeserialize(\"out.json\") = <<1, 2>>\n\
         Init == x = 0\nNext == x' = (x + 1) % 4\n\
         Inv == x < 3 \\/ JsonSerialize(\"late.json\", <<x>>)\n====\n",
    );
    write("Effects.cfg", "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let spec = dir.path().join("Effects.tla");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = warpspec(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .current_dir(dir.path())
        .output()
        .unwrap();
        let v = json(&out);
        assert_stopped(backend, &out, &v, ("runner", "unsupported builtin"));
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        // startup, which runs before a backend is chosen, has printed and written as TLC does,
        // and nothing of the search has
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"mode\", \"bfs\">>"]),
            "{backend}: {v}"
        );
        let written = std::fs::read_to_string(dir.path().join("out.json")).expect("out.json");
        assert_eq!(written, "[1,2]", "{backend}");
        std::fs::remove_file(dir.path().join("out.json")).expect("remove out.json");
        assert!(!dir.path().join("late.json").exists());
    }
    // file names resolve against the directory warpspec runs in, as against TLC's
    let check = || {
        let out = tier0(&[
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
        assert_eq!(
            v["prints"],
            serde_json::json!(["<<\"mode\", \"bfs\">>"]),
            "{v}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.path().join("out.json")).expect("out.json"),
            "[1,2]"
        );
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(counts(&v), (4, 5, 4));
        assert_eq!(std::fs::read(dir.path().join("late.json")).unwrap(), b"[3]");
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

/// `--coverage` lists an action the generator proves can never be taken at 0:0, and each row
/// where the spec defines its operator, as TLC does (`java tlc2.TLC -workers 1 -coverage 1`)
#[test]
fn coverage_lists_untaken_actions_where_the_spec_defines_them() {
    let spec = "tests/specs/CoverageDead.tla";
    let out = run(&["check", spec, "--cpu", "--coverage", "--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(
        coverage_rows(&v),
        [
            ("Init".to_string(), 1, 1),
            ("Up".to_string(), 2, 2),
            ("Reset".to_string(), 0, 0),
            ("Step".to_string(), 0, 0),
            ("Down".to_string(), 0, 2)
        ]
    );
    assert_eq!(
        v["coverage"][2]["location"], "line 8, col 1 to line 8, col 5 of module CoverageDead",
        "{v}"
    );

    let human = run(&["check", spec, "--cpu", "--coverage"]);
    let text = stdout(&human);
    for row in [
        "  <Init line 6, col 1 to line 6, col 4 of module CoverageDead>: 1:1\n",
        "  <Step line 9, col 1 to line 9, col 7 of module CoverageDead>: 0:0  <- never generated a state\n",
        "  <Down line 10, col 1 to line 10, col 4 of module CoverageDead>: 0:2\n",
    ] {
        assert!(text.contains(row), "{row:?} in:\n{text}");
    }

    // TLC 2026.12.01's rows (`java tlc2.TLC -coverage 1`): a dead Next that is the only
    // action, never an operator that only calls another, and each action by where the spec
    // defines it, an instance's where the spec names the instance, module by module
    for (spec, want) in [
        (
            "DeadOnly",
            &[
                "  <Init line 4, col 1 to line 4, col 4 of module DeadOnly>: 1:1\n",
                "  <Next line 5, col 1 to line 5, col 4 of module DeadOnly>: 0:0",
            ][..],
        ),
        (
            "Wrapper",
            &[
                "  <Init line 6, col 1 to line 6, col 4 of module Wrapper>: 1:1\n",
                "  <Dead line 7, col 1 to line 7, col 4 of module Wrapper>: 0:0",
                "  <A line 8, col 1 to line 8, col 1 of module Wrapper>: 0:1\n",
            ],
        ),
        (
            "CoverageOuter",
            &[
                "  <Init line 7, col 1 to line 7, col 4 of module CoverageOuter>: 1:1\n",
                "  <I!Zed line 6, col 1 to line 6, col 1 of module CoverageOuter>: 2:2\n",
                "  <Back line 8, col 1 to line 8, col 4 of module CoverageOuter>: 0:1\n",
                "  <Aaa line 9, col 1 to line 9, col 3 of module CoverageOuter>: 0:1\n",
            ],
        ),
        // the root module's actions, then each extended module's in the order it names them
        (
            "CoverageModules",
            &[
                "  <Init line 5, col 1 to line 5, col 4 of module CoverageModules>: 1:1\n",
                "  <Here line 6, col 1 to line 6, col 4 of module CoverageModules>: 1:5\n",
                "  <Second line 3, col 1 to line 3, col 6 of module CoverageFromB>: 1:5\n",
                "  <First line 3, col 1 to line 3, col 5 of module CoverageFromA>: 1:5\n",
                "  <Third line 4, col 1 to line 4, col 5 of module CoverageFromA>: 1:5\n",
            ],
        ),
    ] {
        let path = format!("tests/specs/tlc/{spec}.tla");
        let out = run(&["check", &path, "--cpu", "--coverage"]);
        let text = stdout(&out);
        let rows: Vec<&str> = text.lines().filter(|l| l.starts_with("  <")).collect();
        assert_eq!(rows.len(), want.len(), "{spec}:\n{text}");
        for (row, want) in rows.iter().zip(want) {
            assert!(
                format!("{row}\n").starts_with(want),
                "{spec}: {row:?} is not {want:?}:\n{text}"
            );
        }
    }
}

/// `--dump-dot` and `--coverage` under a VIEW search the graph of views, keeping the first
/// state of each view, as TLC does (`java tlc2.TLC -workers 1 -coverage 1 -dump
/// dot,actionlabels`, results/tlc/dump/viewhistory.dot), and stop where the plain search does
/// on an error evaluating the view of an initial state
#[test]
fn dump_dot_and_coverage_under_a_view_match_tlc() {
    let dir = tempfile::tempdir_in(target()).expect("temp dir");
    let dot = dir.path().join("view.dot");
    for backend in harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "specs/regress/ViewHistory.tla",
            "--cpu",
            "--coverage",
            "--dump-dot",
            dot.to_str().expect("utf-8 path"),
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        let tlc = std::fs::read_to_string(repo().join("results/tlc/dump/viewhistory.dot"))
            .expect("TLC's dump");
        assert_eq!(
            parse_dot(&std::fs::read_to_string(&dot).expect("the dump")),
            parse_dot(&tlc)
        );
        assert_eq!(
            coverage_rows(&v),
            [
                ("Init".to_string(), 1, 1),
                ("Up".to_string(), 3, 3),
                ("Down".to_string(), 0, 3)
            ]
        );

        let out = run(&[
            "check",
            "specs/regress/ViewEvalError.tla",
            "specs/regress/ViewEvalErrorInit.cfg",
            "--cpu",
            "--coverage",
            "--json",
            "--cpu-backend",
            backend,
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{v}");
        assert_eq!(v["error"]["kind"], "view_evaluation", "{v}");
    }

    // with liveness PROPERTIES the liveness pass on the graph of views runs first and gives
    // the plain search's verdict, TLC's: Live holds, and Settles fails
    for (cfg, backend, code, property) in harness::active_rows(
        [
            ("ViewLive", "jit", 0, None),
            ("ViewLive", "rustc", 0, None),
            ("ViewLiveFail", "jit", 13, Some("Settles")),
            ("ViewLiveFail", "rustc", 13, Some("Settles")),
            ("ViewLiveFail", "auto", 13, Some("Settles")),
        ],
        |row| row.1,
    ) {
        let out = run(&[
            "check",
            "specs/regress/ViewLive.tla",
            &format!("specs/regress/{cfg}.cfg"),
            "--cpu",
            "--cpu-backend",
            backend,
            "--coverage",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{cfg} {backend}: {v}");
        match property {
            None => assert_eq!(counts(&v), (2, 3, 2), "{cfg} {backend}: {v}"),
            Some(p) => assert_eq!(v["violation"]["property"], p, "{cfg} {backend}: {v}"),
        }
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

/// `--dump-dot` labels each edge with the action's whole call as TLC 2026.11.28's
/// `-workers 1 -dump dot,actionlabels` does (`results/tlc/dump/dotlabels.dot`): its arguments
/// with no space between them, and a bare name for an action with none, on every CPU backend.
/// Under `colorize` an operator's calls share one color, numbered in the order TLC meets them
#[test]
fn dump_dot_labels_each_call_as_tlc_does_on_every_cpu_backend() {
    let spec = "tests/specs/DotLabels.tla";
    let tlc = parse_dot(
        &std::fs::read_to_string(repo().join("results/tlc/dump/dotlabels.dot"))
            .expect("TLC's dump"),
    );
    let mut labels: Vec<&str> = tlc.edges.iter().map(|e| e.2.as_str()).collect();
    labels.sort_unstable();
    labels.dedup();
    assert_eq!(
        labels,
        [
            "Done",
            "RMPrepare(r1)",
            "RMPrepare(r2)",
            "Send(r1,r2)",
            "Send(r2,r1)"
        ]
    );
    assert_eq!(tlc.edges.len(), 17);

    let dir = tempfile::tempdir().expect("temp dir");
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        // the compiled pipeline takes no assignment inside Done's `\A`, so the compiled
        // backends check the same model with the assignment outside it
        let spec = match backend {
            "jit" | "rustc" => "tests/specs/DotLabelsSplit.tla",
            _ => spec,
        };
        let dot = dir.path().join(format!("{backend}.dot"));
        let dot_arg = dot.to_str().expect("utf-8 path");
        let out = run(&[
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            backend,
            "--dump-dot",
            dot_arg,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["dump_dot"]["nodes"], 9, "{backend}: {v}");
        assert_eq!(v["dump_dot"]["edges"], 17, "{backend}: {v}");
        let ours = parse_dot(&std::fs::read_to_string(&dot).expect("the dump"));
        assert_eq!(ours, tlc, "{backend}");

        // the colors come from each call's operator, as TLC numbers them from 2
        let colored = dir.path().join(format!("{backend}-colorize.dot"));
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-dump", "dot,actionlabels,colorize"])
            .arg(&colored)
            .arg(spec)
            .cpu_backend_env(backend)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        assert_eq!(out.status.code(), Some(0), "{backend}: {}", stdout(&out));
        let text = std::fs::read_to_string(&colored).expect("the colored dump");
        let mut colors: Vec<(&str, &str)> = text
            .lines()
            .filter(|l| l.contains(" -> "))
            .map(|l| {
                let attrs = l.split_once(" [label=\"").expect("an edge").1;
                let (label, rest) = attrs.split_once("\",color=\"").expect("a color");
                let (color, _) = rest.split_once('"').expect("a closed color");
                (label, color)
            })
            .collect();
        colors.sort_unstable();
        colors.dedup();
        assert_eq!(
            colors,
            [
                ("Done", "4"),
                ("RMPrepare(r1)", "2"),
                ("RMPrepare(r2)", "2"),
                ("Send(r1,r2)", "3"),
                ("Send(r2,r1)", "3"),
            ],
            "{backend}"
        );
        for legend in [
            "Done [label=\"Done\",fillcolor=4]",
            "RMPrepare [label=\"RMPrepare\",fillcolor=2]",
            "Send [label=\"Send\",fillcolor=3]",
        ] {
            assert!(text.lines().any(|l| l == legend), "{backend}: {legend}");
        }
    }
}

#[test]
fn dump_dot_and_coverage_match_tlc() {
    struct Case {
        args: &'static [&'static str],
        /// TLC 2026.11.28's `-workers 1 -dump dot,actionlabels` of the same model
        oracle: &'static str,
        exit: i32,
        /// TLC's `-coverage` rows (distinct:generated), with an action's disjuncts summed. A run
        /// that stops early counts the rebuilding of its trace too
        coverage: &'static [(&'static str, u64, u64)],
        pruned: u64,
    }
    let cases = [
        Case {
            args: &["tests/specs/Jugs.tla", "tests/specs/JugsTypeOK.cfg"],
            oracle: "jugs-ok",
            exit: 0,
            coverage: &[
                ("Init", 1, 1),
                ("FillSmall", 3, 16),
                ("FillBig", 3, 16),
                ("EmptySmall", 2, 16),
                ("EmptyBig", 1, 16),
                ("SmallToBig", 3, 16),
                ("BigToSmall", 3, 16),
            ],
            pruned: 0,
        },
        Case {
            // TLC: Inc 3:8, two of which the CONSTRAINT pruned; Stuck is never enabled
            args: &["tests/specs/Coverage.tla"],
            oracle: "coverage",
            exit: 0,
            coverage: &[
                ("Init", 1, 1),
                ("Inc", 3, 8),
                ("Dec", 0, 6),
                ("Flip", 4, 24),
                ("Wait", 0, 20),
                ("Stuck", 0, 0),
            ],
            pruned: 2,
        },
        Case {
            // TLC lists Decide's two disjuncts apart, 7:12 and 13:54, and Init as TCInit
            args: &["corpus/examples/specifications/transaction_commit/TCommit.tla"],
            oracle: "tcommit",
            exit: 0,
            coverage: &[("Init", 1, 1), ("Prepare", 13, 27), ("Decide", 20, 66)],
            pruned: 0,
        },
        Case {
            // the dump stops after the state that violates NotSolved, as TLC's does
            args: &["tests/specs/Jugs.tla"],
            oracle: "jugs-notsolved",
            exit: 12,
            coverage: &[
                ("Init", 3, 3),
                ("FillSmall", 2, 24),
                ("FillBig", 3, 24),
                ("EmptySmall", 1, 20),
                ("EmptyBig", 1, 18),
                ("SmallToBig", 3, 18),
                ("BigToSmall", 3, 18),
            ],
            pruned: 0,
        },
        Case {
            // and before the state with no successor
            args: &["tests/specs/Countdown.tla"],
            oracle: "countdown",
            exit: 11,
            coverage: &[("Init", 3, 3), ("Next", 3, 9)],
            pruned: 0,
        },
        Case {
            // Big's step to x = 2 fails Small before Div's division by zero runs, so TLC exits
            // 12 on Small and writes Big's step to the dump
            args: &["tests/specs/DivStep.tla"],
            oracle: "divstep",
            exit: 12,
            coverage: &[("Init", 2, 2), ("Big", 1, 3), ("Div", 0, 0)],
            pruned: 0,
        },
        Case {
            // A builds x = 1 once and B, the next action, three times: each copy keeps the
            // action that built it
            args: &["tests/specs/MultiLabel.tla"],
            oracle: "multilabel",
            exit: 0,
            coverage: &[("Init", 1, 1), ("A", 1, 1), ("B", 0, 3)],
            pruned: 0,
        },
        Case {
            // the CONSTRAINT prunes the initial state's only successor, and TLC still ranks it
            args: &["tests/specs/OnlyPruned.tla"],
            oracle: "onlypruned",
            exit: 0,
            coverage: &[("Init", 1, 1), ("Next", 0, 1)],
            pruned: 1,
        },
        Case {
            // the first rank group holds both initial states, though only x = 1 has a successor
            args: &["tests/specs/InitRank.tla"],
            oracle: "initrank",
            exit: 0,
            coverage: &[("Init", 2, 2), ("Next", 1, 1)],
            pruned: 0,
        },
        Case {
            // and when x = 0 deadlocks before x = 1 is expanded
            args: &["tests/specs/InitRank.tla", "tests/specs/InitRankDead.cfg"],
            oracle: "initrank-dead",
            exit: 11,
            coverage: &[("Init", 4, 4), ("Next", 0, 0)],
            pruned: 0,
        },
        Case {
            // TLC lists Unused, which can never be taken, at 0:0; the generated model has no
            // slot for it, so its row comes from the generator's list of Next's actions
            args: &["tests/specs/MissingAction.tla"],
            oracle: "missingaction",
            exit: 0,
            coverage: &[("Init", 1, 1), ("Stay", 0, 1), ("Unused", 0, 0)],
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
        let want: Vec<(String, u64, u64)> = (c.coverage.iter())
            .map(|&(a, d, g)| (a.to_string(), d, g))
            .collect();
        assert_eq!(rows, want, "{}", c.oracle);
        assert_eq!(v["coverage_constraint_pruned"], c.pruned, "{}", c.oracle);
        if c.exit == 0 {
            let (distinct, generated, _) = counts(&v);
            assert_eq!(rows.iter().map(|r| r.1).sum::<u64>(), distinct);
            assert_eq!(rows.iter().map(|r| r.2).sum::<u64>(), generated);
        } else {
            let trace = v["trace"].as_array().expect("a trace");
            assert!(!trace.is_empty(), "{}", c.oracle);
        }
    }

    // a violating state Next generates three times is one edge, as the dump and the counts
    // stop at the first, where TLC's totals do
    let dot = dir.path().join("repeat.dot");
    let dot_arg = dot.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "tests/specs/RepeatBad.tla",
        "--coverage",
        "--dump-dot",
        dot_arg,
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12));
    let v = json(&out);
    // TLC generates the three copies again each time it rebuilds the trace
    assert_eq!(coverage_rows(&v)[1], ("Next".to_string(), 1, 7));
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
        let tla = format!("tests/specs/{spec}.tla");
        for extra in [&[][..], &["--coverage", "--dump-dot", live_arg][..]] {
            let mut args = vec!["check", tla.as_str(), "--cpu", "--json"];
            args.extend(extra);
            let out = run(&args);
            assert_eq!(out.status.code(), Some(13), "{spec} {extra:?}");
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
    for (spec, code) in [("InvBoundInit", 12), ("InitProp", 13)] {
        let tla = format!("tests/specs/{spec}.tla");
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

    // an action PROPERTY's dump and totals stop at the first step that fails it, where TLC's do,
    // and the coverage adds what TLC generates rebuilding the trace to it twice
    let act = dir.path().join("actfirst.dot");
    let act_arg = act.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "tests/specs/ActFirst.tla",
        "--cpu",
        "--coverage",
        "--dump-dot",
        act_arg,
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(13), "{}", stdout(&out));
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
        [("Init".to_string(), 2, 2), ("Next".to_string(), 1, 5)]
    );

    // and at the first step whose action PROPERTY fails to evaluate: A's step to x = 1, so
    // B's step from the same state is not written. The replay of the error writes that edge
    // once more
    let act = dir.path().join("actionfail.dot");
    let act_arg = act.to_str().expect("utf-8 path");
    let out = run(&[
        "check",
        "tests/specs/ActionFail.tla",
        "--cpu",
        "--coverage",
        "--dump-dot",
        act_arg,
        "--json",
    ]);
    // TLC's exit for a false Assert evaluating an action property
    assert_eq!(out.status.code(), Some(14), "{}", stdout(&out));
    let tlc = parse_dot(
        &std::fs::read_to_string(repo().join("results/tlc/dump/actionfail.dot"))
            .expect("TLC's dump"),
    );
    let ours = parse_dot(&std::fs::read_to_string(&act).expect("the dump"));
    assert_eq!(ours, tlc);
    let step = ("x = 0".to_string(), "x = 1".to_string(), "A".to_string());
    assert_eq!(ours.edges, [step.clone(), step]);

    // a run that ends in an error still reports what it explored: a step that fails to
    // evaluate stops LiveDiv's search before any state is new, and Prop's conjunct fails to
    // evaluate on LiveAssert's first step, x = 0 to itself, which the replay writes once more
    // TLC counts Init again where it rebuilds a trace, and Next where it replays the error
    for (spec, extra, code, init, next, graph) in [
        // Next's division by zero, the Integers module's error, exits 255 as in TLC
        ("LiveDiv", &["--skip-liveness"][..], 255, 2, (0, 0), (1, 0)),
        ("LiveAssert", &[][..], 14, 1, (0, 5), (1, 2)),
    ] {
        let tla = format!("tests/specs/{spec}.tla");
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
                ("Init".to_string(), init, init),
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
    let out = run(&["check", "tests/specs/DivStep.tla", "--coverage", "--json"]);
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["coverage_constraint_pruned"], 0);

    // the human report prints TLC's coverage lines and flags the action that did nothing
    let human = run(&["check", "tests/specs/Coverage.tla", "--coverage"]);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    for line in [
        "Coverage (distinct states found:states generated, per action):",
        "  <Inc line 11, col 1 to line 11, col 3 of module Coverage>: 3:8\n",
        "  <Stuck line 15, col 1 to line 15, col 5 of module Coverage>: 0:0  <- never generated a state",
        "Warning: 1 action generated no states (zero coverage): Stuck.",
        "The constraints pruned 2 of the generated successors.",
    ] {
        assert!(text.contains(line), "{line:?} in\n{text}");
    }
    assert!(!text.contains("Wrote the state graph"), "{text}");
}

/// `--no-deadlock` is a model of its own in the cache, so neither check runs the other's code, and
/// a second run of each reuses its own
#[test]
fn no_deadlock_reuses_the_cached_runner() {
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |extra: &[&str], hit: bool| {
        let spec = "specs/regress/TraceDeadlock.tla";
        let dir = cache.path().to_str().expect("utf-8 path");
        let base = ["check", spec, "--cpu", "--json", "--cache-dir", dir];
        let out = run(&[&base[..], extra].concat());
        let v = json(&out);
        assert_eq!(v["cache"]["hit"], hit, "{extra:?}: {v}");
        (out.status.code(), v)
    };
    // TLC v1.8.0: a deadlock after 7 distinct and 8 generated states at depth 4, and with
    // CHECK_DEADLOCK FALSE 13 distinct, 15 generated, depth 7
    let mut keys = Vec::new();
    for (extra, exit, result, tlc, model) in [
        (&[][..], 11, "deadlock", (7, 8, 4), "deadlock check true"),
        (
            &["--no-deadlock"],
            0,
            "ok",
            (13, 15, 7),
            "deadlock check false (--no-deadlock)",
        ),
    ] {
        for hit in [false, true] {
            let (code, v) = check(extra, hit);
            assert_eq!(code, Some(exit), "{extra:?}: {v}");
            assert_eq!(v["result"], result, "{extra:?}: {v}");
            assert_eq!(counts(&v), tlc, "{extra:?}: {v}");
            assert!(
                v["model"].as_str().is_some_and(|m| m.contains(model)),
                "{extra:?}: {v}"
            );
            keys.push(v["cache"]["key"].clone());
        }
    }
    assert_eq!((&keys[0], &keys[2]), (&keys[1], &keys[3]));
    assert_ne!(keys[0], keys[2]);
}

#[test]
fn error_in_next_prints_its_trace_and_names_the_action() {
    let spec = "specs/regress/TraceOverflow.tla";
    let out = run(&["check", spec, "--cpu", "--json"]);
    // a division by zero, the Integers module's error, which TLC exits 255 on
    assert_eq!(out.status.code(), Some(255));
    let v = json(&out);
    assert_eq!(v["result"], "error");
    assert_eq!(v["error"]["kind"], "next_evaluation");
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
    assert_eq!(human.status.code(), Some(255), "{text}");
    assert!(
        text.contains(
            "The second argument of \\div is 0.\nError: Evaluating Next failed computing a successor of state 3 with action Div.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0"
        ),
        "{text}"
    );
    assert!(text.contains("State 3: <Inc>\nx = 2"), "{text}");

    // --dfid and --simulate stop with the path they hold, ending at x = 2, and exit 255 as
    // TLC does for any error computing a successor there
    for mode in [
        &["--dfid", "10"][..],
        &["--simulate", "--num-traces", "50", "--seed", "3"][..],
    ] {
        let out = run(&[&["check", spec, "--cpu", "--json"][..], mode].concat());
        assert_eq!(out.status.code(), Some(255), "{mode:?}");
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

/// The pid of `parent`'s child whose executable is named `program`, once it has one, or why
/// it has none
#[cfg(target_os = "linux")]
fn child_running(
    parent: &mut std::process::Child,
    program: &str,
    within: std::time::Duration,
) -> Result<i32, String> {
    let start = Instant::now();
    while start.elapsed() < within {
        if let Some(status) = parent.try_wait().map_err(|e| e.to_string())? {
            return Err(format!(
                "warpspec exited with {status} before starting {program}"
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
            let runs = std::fs::read_link(format!("/proc/{pid}/exe"))
                .is_ok_and(|exe| exe.file_name().is_some_and(|name| name == program));
            if ppid == Some(parent.id()) && runs {
                return Ok(pid);
            }
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    }
    Err(format!("no {program} within {within:?}"))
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
    use std::os::unix::process::ExitStatusExt;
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
            "tests/specs/Slow.tla",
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
        default_signals(&mut cmd);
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

/// A spilling check that runs in warpspec's own process, ended by a signal, dies of it and
/// leaves no spill directory, as one whose runner is a child does
#[cfg(unix)]
#[test]
fn a_spilling_check_in_process_killed_by_a_signal_leaves_no_spill_directory() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;

    let log = target().join("inproc_spill_signal.log");
    for sig in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP, libc::SIGQUIT] {
        let spill = fresh_dir(&format!("inproc-spill-sig{sig}"));
        std::fs::create_dir_all(&spill).expect("spill dir");
        // another process's spill directory, a user's file in one, a user's directory and one
        // reached through a link are not this check's to remove
        let outside = fresh_dir(&format!("inproc-spill-sig{sig}-outside"));
        std::fs::create_dir_all(outside.join("warpspec-spill-1-99")).expect("a linked directory");
        std::os::unix::fs::symlink(&outside, spill.join("link")).expect("a link");
        for dir in ["warpspec-spill-1-17", "warpspec-spill-1-18", "keep"] {
            std::fs::create_dir(spill.join(dir)).expect("another's directory");
        }
        let notes = spill.join("warpspec-spill-1-18/notes.txt");
        std::fs::write(&notes, "keep").expect("a user's file");
        let mut cmd = warpspec(&[
            "check",
            "tests/specs/Slow.tla",
            "--cpu",
            "--threads",
            "2",
            "--compact",
            "1024",
            "--spill",
            spill.to_str().expect("utf-8"),
            "--spill-ram",
            "0",
        ]);
        default_signals(&mut cmd);
        let mut child = cmd
            .stdout(Stdio::null())
            .stderr(std::fs::File::create(&log).expect("create the log"))
            .spawn()
            .expect("spawn warpspec");
        let pid = child.id();
        // the spill tier names its directory by the pid of the process that searches, which
        // here is warpspec itself
        let ours = format!("warpspec-spill-{pid}-");
        let start = Instant::now();
        while !std::fs::read_dir(&spill)
            .expect("spill dir")
            .flatten()
            .any(|e| e.file_name().to_string_lossy().starts_with(&ours))
        {
            if start.elapsed() > std::time::Duration::from_secs(900) {
                let _ = child.kill();
                panic!(
                    "no spill directory of {pid} appeared: {}",
                    std::fs::read_to_string(&log).unwrap_or_default()
                );
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }

        // SAFETY: kill has no memory-safety preconditions
        assert_eq!(unsafe { libc::kill(pid as i32, sig) }, 0);
        let status = child.wait().expect("wait for warpspec");
        assert_eq!(status.signal(), Some(sig), "warpspec exits by the signal");
        let mut left: Vec<_> = std::fs::read_dir(&spill)
            .expect("spill dir")
            .flatten()
            .map(|e| e.file_name().into_string().expect("utf-8"))
            .collect();
        left.sort();
        assert_eq!(
            left,
            ["keep", "link", "warpspec-spill-1-17", "warpspec-spill-1-18"],
            "signal {sig}"
        );
        assert_eq!(std::fs::read_to_string(&notes).expect("the notes"), "keep");
        assert!(outside.join("warpspec-spill-1-99").is_dir());
    }
}

#[cfg(target_os = "linux")]
#[test]
fn killing_warpspec_kills_its_runner() {
    use std::os::unix::process::ExitStatusExt;
    use std::process::Stdio;

    // SIGKILL runs no handler in warpspec: the runner's parent-death signal ends it. Only the
    // rustc backend runs a check outside warpspec's own process
    let log = target().join("killing_warpspec.log");
    for sig in [libc::SIGTERM, libc::SIGINT, libc::SIGQUIT, libc::SIGKILL] {
        let mut cmd = warpspec(&[
            "check",
            "tests/specs/Slow.tla",
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--threads",
            "2",
        ]);
        default_signals(&mut cmd);
        let mut child = cmd
            .stdout(Stdio::null())
            .stderr(std::fs::File::create(&log).expect("create the log"))
            .spawn()
            .expect("spawn warpspec");
        let mut guard = KillOnPanic(Some(child.id() as i32));
        // the first run compiles the runner
        let runner = child_running(&mut child, "runner", std::time::Duration::from_secs(900))
            .unwrap_or_else(|e| {
                panic!("{e}: {}", std::fs::read_to_string(&log).unwrap_or_default())
            });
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

/// A check of a model whose state, at `--int-bits 32`, is wider than the 512 words the model
/// ABI's drivers take, so only the rustc runner runs it
const PAST_WIDTH: [&str; 7] = [
    "check",
    "tests/specs/PastWidth.tla",
    "tests/specs/PastWidth.cfg",
    "--cpu",
    "--int-bits",
    "32",
    "--json",
];

/// The fields of a JSON report every CPU backend must agree on: the verdict, its exit code,
/// the counts, and the violation (or `--continue`'s violations), error and trace
fn verdict(v: &Value) -> Value {
    let s = ["stats", "compiled_bfs", "stopped_bfs"]
        .into_iter()
        .map(|k| &v[k])
        .find(|s| s.is_object())
        .unwrap_or(&Value::Null);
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
/// pass, invariant violations and a deadlock with their traces, an error in Next with the
/// action that raised it, an invariant's evaluation error, TLC's 32-bit overflow included, and
/// under `--no-deadlock` the pass or the violation past the deadlock
#[test]
fn cpu_backends_agree_with_each_other_and_tlc() {
    // TLC 2026.11.28's exit, and its distinct and generated states and depth where it stopped
    type Case = (
        &'static str,
        &'static [&'static str],
        &'static str,
        i32,
        (u64, u64, u64),
    );
    let cases: [Case; 10] = [
        ("ChooseOrderVar", &[], "ok", 0, (216, 494, 6)),
        ("TraceRich", &[], "violation", 12, (131, 167, 6)),
        ("TraceValues", &[], "violation", 12, (70, 71, 2)),
        ("TraceDeadlock", &[], "deadlock", 11, (7, 8, 4)),
        ("TraceDeadlock", &["--no-deadlock"], "ok", 0, (13, 15, 7)),
        ("DeadBeforeInv", &[], "deadlock", 11, (3, 3, 2)),
        (
            "DeadBeforeInv",
            &["--no-deadlock"],
            "violation",
            12,
            (4, 4, 3),
        ),
        // TLC's 32-bit overflow evaluating Inv at x = 128
        ("IntOverflow", &["--tlc-ints"], "error", 76, (129, 129, 129)),
        // a division by zero, which TLC exits 255 on
        ("TraceOverflow", &[], "error", 255, (4, 6, 4)),
        ("MemoChecks", &[], "error", 76, (2, 2, 2)),
    ];
    for (name, flags, result, code, want) in cases {
        let spec = format!("specs/regress/{name}.tla");
        let cfg = format!("specs/regress/{name}.cfg");
        let mut seen: Vec<(&str, Value)> = Vec::new();
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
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
            assert_eq!(counts(&v), want, "{name} {flags:?} {backend}: {v}");
            if name == "TraceOverflow" {
                assert_eq!(v["error"]["action"], "Div", "{backend}: {v}");
            }
            seen.push((backend, verdict(&v)));
        }
        let (_, rustc) = seen.last().expect("two backends");
        for (backend, v) in &seen {
            assert_eq!(v, rustc, "{name} {flags:?}: {backend} and rustc disagree");
        }
    }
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
        /// The CPU backends that check it: the JIT, and the rustc runner too for a model that
        /// checks the states a CONSTRAINT prunes
        backends: &'static [&'static str],
    }
    let case = |module, cfg, result, code, property, counts| Case {
        module,
        cfg,
        result,
        code,
        property,
        counts,
        backends: &["jit"],
    };
    let cases = [
        case("FloorDiv", "FloorDiv", "ok", 0, None, Some((90, 180, 1))),
        // TLC's % stops on a divisor that is not positive, here while computing the initial
        // states
        case("FloorDiv", "FloorDivModErr", "error", 75, None, None),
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
        // IntInv is checked on the states CONSTRAINT Bounds prunes too
        Case {
            backends: &["jit", "rustc"],
            ..case(
                "InitPastBound",
                "InitPastBound",
                "violation",
                12,
                Some("IntInv"),
                None,
            )
        },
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
            for backend in crate::harness::active_backends(c.backends) {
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
/// of a set, beside kept successors) reach the same report under jit and rustc: the
/// model ABI's backend sends one overflow event and counts the rest, so the stop on the error
/// and, under `--continue`, on the deadlock TLC finds where that error left `x = 2` with no
/// successor, with TLC's totals there, match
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
    // a division by zero is the Integers module's error, which TLC exits 255 on
    let cases = [
        case("MultiOverflow", &[], "error", 255, Some("DivA")),
        case(
            "MultiOverflow",
            &["--no-deadlock"],
            "error",
            255,
            Some("DivA"),
        ),
        // TLC -continue finds `x = 2` deadlocked after DivA raised before any successor,
        // and stops there (exit 11) before NoY1 fails a level later
        case("MultiOverflow", &["--continue"], "deadlock", 11, None),
        // TLC meets DivA's error first and exits 255; the violation in its level is not
        // surely TLC's, so the run stops on the error
        case("MultiOverflowInv", &[], "error", 255, None),
        case("MultiOverflowInv", &["--no-deadlock"], "error", 255, None),
        case("MultiOverflowInv", &["--continue"], "deadlock", 11, None),
    ];
    for Case {
        cfg,
        flags,
        result,
        code,
        action,
    } in cases
    {
        let cfg = format!("tests/specs/{cfg}.cfg");
        let mut seen: Vec<(&str, Value)> = Vec::new();
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let mut args = vec![
                "check",
                "tests/specs/MultiOverflow.tla",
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
                // TLC's 26 generated, 9 distinct and 3 left on the queue, at depth 3
                let bfs = &v["compiled_bfs"];
                let at_stop = [
                    &bfs["distinct"],
                    &bfs["generated"],
                    &bfs["queue"],
                    &bfs["depth"],
                ];
                assert_eq!(
                    at_stop.map(|n| n.as_u64()),
                    [Some(9), Some(26), Some(3), Some(3)],
                    "{at}: {v}"
                );
                assert_eq!(
                    v["error_before_stop"]["kind"], "next_evaluation",
                    "{at}: {v}"
                );
                assert_eq!(
                    v["invariants_before_stop"],
                    serde_json::json!([]),
                    "{at}: {v}"
                );
            }
            seen.push((backend, verdict(&v)));
        }
        let (_, rustc) = seen.last().expect("two backends");
        for (backend, v) in &seen {
            assert_eq!(v, rustc, "{cfg} {flags:?}: {backend} and rustc disagree");
        }
    }
}

/// A JSON report without what may differ between two runs of the same check: timings, rates,
/// memory and the table sized from it, the cache, the CPU backend, the name the runner gives
/// the model, and the bytes the liveness checks allocated, which depend on which worker's
/// pool each check drew from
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
    // the first note names the backend the command asked for
    if let Some(notes) = v.get_mut("notes").and_then(Value::as_array_mut) {
        notes.retain(|n| {
            !n.as_str()
                .is_some_and(|n| n.starts_with("Requested backend: "))
        });
    }
    if let Some(r) = v.get_mut("runner").and_then(Value::as_object_mut) {
        r.remove("spec");
        // the fingerprint table is sized from the memory free when the run starts
        if let Some(x) = r.get_mut("extra").and_then(Value::as_object_mut) {
            x.remove("slots");
            x.remove("auto");
            if let Some(l) = x.get_mut("liveness").and_then(Value::as_object_mut) {
                l.remove("array_bytes");
            }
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
    let t = "tests/specs";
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
        (r, "LiveReview", "LiveReviewImpliedError", &[], "error", 14),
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
        (r, "FairScope", "FairScopeOwn", &[], "violation", 13),
        // its atom raises on the initial state, where TLC exits 255 (TLC 2026.11.28)
        (r, "SearchOrder", "SearchOrderLiveFails", &[], "error", 255),
        // a step atom raises only the errors TLC's evaluation of A reaches
        (r, "LiveStepEval", "LiveStepEvalOr", &[], "ok", 0),
        (r, "LiveStepEval", "LiveStepEvalExists", &[], "ok", 0),
        (
            r,
            "LiveStepEval",
            "LiveStepEvalForall",
            &[],
            "violation",
            13,
        ),
        (r, "LiveStepEval", "LiveStepEvalFork", &[], "ok", 0),
        (r, "LiveStepEval", "LiveStepEvalReached", &[], "error", 255),
        (r, "LiveStepEval", "LiveStepEvalAction", &[], "ok", 0),
        (r, "LiveStepEval", "LiveStepEvalBox", &[], "ok", 0),
        (r, "LiveStepEvalArena", "LiveStepEvalArena", &[], "ok", 0),
        (
            r,
            "LiveStepEvalArena",
            "LiveStepEvalArenaAction",
            &[],
            "ok",
            0,
        ),
        (
            r,
            "LiveStepEvalArena",
            "LiveStepEvalArenaBox",
            &[],
            "error",
            255,
        ),
        // [A]_v in a temporal formula evaluates A first, on every edge, then v where A is false
        (r, "LiveBoxOrder", "LiveBoxOrderStutter", &[], "error", 255),
        (r, "LiveBoxOrder", "LiveBoxOrderSame", &[], "error", 255),
        (r, "LiveBoxOrder", "LiveBoxOrderConst", &[], "error", 255),
        (r, "LiveBoxOrder", "LiveBoxOrderLet", &[], "error", 255),
        (r, "LiveBoxOrder", "LiveBoxOrderSub", &[], "ok", 0),
        // ENABLED <<A>>_v over an interned set reaches an error past a stuttering member on the
        // initial state, where TLC exits 255
        (r, "InternEnabled", "InternEnabledBad", &[], "error", 255),
        // ENABLED <<A>>_v of an A that leaves a variable of v unassigned is TLC's error, on the
        // initial state, and at x = 1 for the CASE with no arm there, where TLC exits 255 too
        (
            r,
            "EnabledUnassigned",
            "EnabledUnassignedPlain",
            &[],
            "error",
            255,
        ),
        (
            r,
            "EnabledUnassigned",
            "EnabledUnassignedDom",
            &[],
            "error",
            255,
        ),
        (
            r,
            "EnabledUnassigned",
            "EnabledUnassignedLoop",
            &[],
            "error",
            255,
        ),
        (
            r,
            "EnabledUnassigned",
            "EnabledUnassignedCase",
            &[],
            "error",
            255,
        ),
        (
            r,
            "InternEnabled",
            "InternEnabledUnassigned",
            &[],
            "error",
            255,
        ),
        (
            r,
            "InternEnabled",
            "InternEnabledUnassignedPlain",
            &[],
            "error",
            255,
        ),
        (t, "MiniLock", "MiniLock", &[], "ok", 0),
        (t, "MiniLock", "MiniLockWeak", &[], "violation", 13),
        (t, "MiniLock", "MiniLockWeak", &["--skip-liveness"], "ok", 0),
        // its atom raises on the initial state, where TLC exits 255 (TLC 2026.11.28)
        (t, "LiveAtomErrors", "LiveAtomStateErr", &[], "error", 255),
        (
            t,
            "LiveAtomErrors",
            "LiveAtomStateOverflow",
            &["--tlc-ints"],
            "error",
            255,
        ),
        (t, "LiveAtomErrors", "LiveAtomFairErr", &[], "error", 255),
        (t, "LiveAtomErrors", "LiveAtomStepErr", &[], "error", 255),
        (
            t,
            "LiveAtomErrors",
            "LiveAtomStepOverflow",
            &["--tlc-ints"],
            "error",
            255,
        ),
        // TLC 2026.11.28 exits 75 for its core evaluator's error in a [][A]_v property
        (t, "LiveAtomErrors", "LiveAtomActionErr", &[], "error", 75),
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
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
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
        let (_, rustc) = seen.last().expect("two backends");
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

    // a fairness action that takes its argument unevaluated
    for backend in crate::harness::active_backends(&["jit", "rustc", "auto"]) {
        let out = run(&[
            "check",
            "specs/regress/FairScope.tla",
            "specs/regress/FairScopeArgs.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
    // the products fit 64-bit integers but no compiled register, and the search deadlocks at
    // x = 3 before either property is judged
    for cfg in ["LiveAtomStateOverflow", "LiveAtomStepOverflow"] {
        let v = declined_then_answered_with(
            &[
                "tests/specs/LiveAtomErrors.tla",
                &format!("tests/specs/{cfg}.cfg"),
            ],
            ("encoding_overflow", "value exceeds compiled register"),
            11,
            (4, 4, 4),
        );
        assert_eq!(v["trace"][3]["tla"]["x"], "3", "{cfg}: {v}");
    }
}

/// PATH without the directories that hold cargo or rustc, as on a machine that installed
/// only warpspec's binaries
fn path_without_cargo() -> std::ffi::OsString {
    let exe = |dir: &Path, tool: &str| {
        dir.join(format!("{tool}{}", std::env::consts::EXE_SUFFIX))
            .is_file()
    };
    let kept: Vec<PathBuf> = std::env::split_paths(&std::env::var_os("PATH").unwrap_or_default())
        .filter(|d| !["cargo", "rustc"].iter().any(|tool| exe(d, tool)))
        .collect();
    std::env::join_paths(kept).expect("a PATH")
}

/// With no cargo on PATH a check runs on the JIT, and a model only rustc can run stops with
/// what to install, rather than a cargo error
#[test]
fn checks_run_without_cargo_on_path() {
    let path = path_without_cargo();
    // a cache of its own, so no runner an earlier check built with cargo stands in
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_TIER0", "off")
            .args(args)
            .arg("--cache-dir")
            .arg(cache.path())
            .env("PATH", &path)
            // `cargo test` names its own cargo, which a user's shell does not
            .env_remove("CARGO")
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .current_dir(repo())
            .output()
            .expect("run warpspec")
    };
    for backend in ["auto", "jit"] {
        let out = check(&[
            "check",
            "specs/regress/InternActionNest.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (158, 727, 8), "{backend}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{backend}: {v}");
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

    // both compiled CPU backends share the 512-word packed LIR state ABI, so a wider model
    // stops cleanly during generation on them, and the default backend interprets it
    let out = check(&PAST_WIDTH);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    let out = check(&[&PAST_WIDTH[..], &["--cpu-backend", "jit"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(
        msg.contains("512"),
        "says why the compiled layout refused it: {v}"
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

    // asked for, the rustc runner needs cargo
    let out = check(&[
        "check",
        "specs/regress/InternActionNest.tla",
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "build", "{v}");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(msg.contains("cargo is not on PATH"), "{v}");
    assert!(
        msg.contains("--cpu-backend rustc"),
        "says why rustc was needed: {v}"
    );
    assert!(
        v["error"]["hint"]
            .as_str()
            .is_some_and(|h| h.contains("rustup")),
        "{v}"
    );
}

/// `--simulate --replay N` walks one behavior of a simulation again, with no cargo on PATH: the
/// behavior it walks alone is the one the whole run reported, with the same trace
#[test]
fn simulation_replays_without_cargo_on_path() {
    let path = path_without_cargo();
    let cache = tempfile::tempdir().expect("temp dir");
    let simulate = |extra: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_TIER0", "off")
            .args([
                "check",
                "tests/specs/Jugs.tla",
                "--simulate",
                "--seed",
                "3",
                "--cpu",
                "--json",
            ])
            .args(extra)
            .arg("--cache-dir")
            .arg(cache.path())
            .env("PATH", &path)
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{extra:?}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{extra:?}: {v}");
        assert_eq!(v["violation"]["property"], "NotSolved", "{extra:?}: {v}");
        v
    };
    let whole = simulate(&[]);
    let failing = whole["simulation"]["failing_trace"]
        .as_u64()
        .expect("a failing behavior");
    let steps = whole["trace"].as_array().expect("a trace");
    let last = steps.last().expect("a last state");
    assert_eq!(last["vars"]["big"], 4, "{whole}");

    let v = simulate(&["--replay", &failing.to_string()]);
    assert_eq!(v["simulation"]["failing_trace"], failing, "{v}");
    assert_eq!(v["trace"], whole["trace"], "{v}");
    // it generated the behavior's states alone
    assert_eq!(v["simulation"]["states_generated"], steps.len(), "{v}");
}

/// `auto` hands a model the CPU LIR lowering cannot encode to the interpreter, with tier 0 on
/// or off, while `jit` and `rustc` stop with the refusal they share; a bad variable or the
/// removed `c` backend is a usage error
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

    let wide = PAST_WIDTH;
    // both jit and rustc share the single LIR lowering (max 512 state words), so a wider
    // model stops cleanly on each and falls back to the interpreter under auto
    for backend in harness::active_backends(&["rustc", "jit"]) {
        let extra = ["--cpu-backend", backend];
        let out = run(&[&wide[..], &extra].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{extra:?}: {v}");
        assert_eq!(v["result"], "stopped", "{extra:?}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{extra:?}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{extra:?}: {v}");
    }
    let runs = [run(&wide), tier0(&wide).output().expect("run warpspec")].map(|out| json(&out));
    for v in &runs {
        assert_eq!(v["cpu_backend"], "interp", "{v}");
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(v), counts(&runs[0]), "{v}");
    }

    // the C model library backend is gone: the flag names the backends left, and so does
    // the variable
    let out = run(&[&wide[..], &["--cpu-backend", "c"]].concat());
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{err}");
    assert!(
        err.contains("invalid value 'c'")
            && err.contains("possible values: auto, jit, rustc, interp"),
        "{err}"
    );
    let out = warpspec(&wide)
        .env("WARPSPEC_CPU_BACKEND", "c")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"]
            .as_str()
            .is_some_and(|m| m == "WARPSPEC_CPU_BACKEND=\"c\": expected auto, jit, rustc or interp"),
        "{v}"
    );

    let out = warpspec(&wide)
        .env("WARPSPEC_CPU_BACKEND", "llvm")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert!(
        v["error"]["message"].as_str().is_some_and(
            |m| m == "WARPSPEC_CPU_BACKEND=\"llvm\": expected auto, jit, rustc or interp"
        ),
        "{v}"
    );
    // the variable picks the backend when the flag does not
    for backend in harness::active_backends(&["interp", "rustc"]) {
        let out = warpspec(&[
            "check",
            "specs/regress/InternActionNest.tla",
            "--cpu",
            "--json",
        ])
        .env("WARPSPEC_CPU_BACKEND", backend)
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(v["cpu_backend"], backend, "{v}");
        assert_eq!(counts(&v), (158, 727, 8), "{v}");
    }
}

/// A model that checks the states its CONSTRAINT prunes, as TLC does, runs on the Cranelift
/// JIT, which makes those checks: `auto` finds the violation only a pruned state shows and
/// prints its trace as the interpreter and the rustc runner do
#[test]
fn pruned_state_checks_run_on_the_jit() {
    let args = ["check", "specs/regress/TracePruned.tla", "--cpu", "--json"];
    // TLC: Inv is violated at x = 4, a successor Small prunes
    let out = run(&args);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    for backend in harness::active_backends(&["interp", "rustc"]) {
        let other = run(&[&args[..], &["--cpu-backend", backend]].concat());
        let r = json(&other);
        assert_eq!(other.status.code(), Some(12), "{r}");
        assert_eq!(v["trace"], r["trace"], "{v}\n{r}");
    }
    let last = &v["trace"][2];
    assert_eq!(last["pruned"], true, "{v}");
    assert_eq!(last["tla"]["pair"], "{2, 4}", "{v}");
    assert_eq!(last["tla"]["r"], "[a |-> 4, b |-> \"hi\"]", "{v}");

    // a PROPERTY's state predicate, checked on the initial states the constraint prunes,
    // fails there as under the interpreter and the rustc runner
    let args = [
        "check",
        "specs/regress/PrunedStart.tla",
        "specs/regress/PrunedStartProp.cfg",
        "--cpu",
        "--json",
    ];
    let out = run(&[&args[..], &["--cpu-backend", "jit"]].concat());
    let v = json(&out);
    assert_eq!(out.status.code(), Some(13), "{v}");
    for backend in harness::active_backends(&["interp", "rustc"]) {
        let other = run(&[&args[..], &["--cpu-backend", backend]].concat());
        let r = json(&other);
        assert_eq!(other.status.code(), Some(13), "{r}");
        assert_eq!(v["violation"], r["violation"], "{v}\n{r}");
        assert_eq!(v["trace"], r["trace"], "{v}\n{r}");
    }
}

/// The code Cranelift compiled is cached, so a second check maps it and compiles nothing. The
/// JSON report names the backend and its workers, and the human one gives the same answer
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
    let cache = dir.path().join("cache");
    let args = [
        "check",
        spec,
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--cache-dir",
        cache.to_str().unwrap(),
    ];
    let cold = json(&run(&args));
    let warm = json(&run(&args));
    for v in [&cold, &warm] {
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(v), (6, 6, 6), "{v}");
        assert_eq!(v["cpu_backend"], "jit", "{v}");
    }
    assert_eq!(cold["cache"]["hit"], false, "{cold}");
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    // the hit is the code cache's: one compiled model there, which the warm check read
    let code: Vec<_> = std::fs::read_dir(cache.join("v1/code"))
        .expect("the code cache")
        .filter_map(|e| e.ok())
        .filter(|e| e.file_name().to_string_lossy().ends_with(".wscode"))
        .collect();
    assert_eq!(code.len(), 1, "expected a single cached model");
    assert_eq!(cold["cache"]["key"], warm["cache"]["key"]);
    assert_eq!(
        code[0].file_name().to_str().unwrap(),
        format!("{}.wscode", cold["cache"]["key"].as_str().unwrap())
    );
    let two = [&args[..], &["--threads", "2"]].concat();
    let v = json(&run(&two));
    assert_eq!(v["cache"]["hit"], true, "{v}");
    assert_eq!(v["cache"]["key"], cold["cache"]["key"]);
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(v["threads"], 2, "{v}");
    assert_eq!(counts(&v), (6, 6, 6), "{v}");
    let two: Vec<&str> = two.into_iter().filter(|a| *a != "--json").collect();
    let human = run(&two);
    let text = stdout(&human);
    assert_eq!(human.status.code(), Some(0), "{text}");
    assert!(
        text.contains("on the CPU (2 threads) with the Cranelift JIT"),
        "{text}"
    );
    assert!(
        text.contains("No error has been found.\n6 states generated, 6 distinct states found"),
        "{text}"
    );
}

/// Cached code is run only as the check that compiled it left it: the code of the same spec's
/// safety-only check in place of its own, alone or with that check's metadata, is compiled
/// again rather than passing a property nothing checked
#[test]
fn a_cached_lowering_cannot_drop_a_liveness_check() {
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |flags: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_TIER0", "off")
            .args([
                "check",
                "specs/regress/LiveCounter.tla",
                "specs/regress/LiveCounterStaysLow.cfg",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--json",
            ])
            .args(flags)
            .arg("--cache-dir")
            .arg(cache.path())
            .env_remove("WARPSPEC_CACHE_DIR")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        (out.status.code(), v)
    };
    // the code and the metadata of the check a report describes
    let files = |v: &Value| {
        let key = v["cache"]["key"].as_str().expect("a key");
        let at = |dir: &str, ext: &str| cache.path().join(format!("v1/{dir}/{key}.{ext}"));
        [at("code", "wscode"), at("meta", "wsmeta")]
    };
    let read = |paths: &[PathBuf; 2]| {
        paths
            .each_ref()
            .map(|p| std::fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display())))
    };
    // TLC: StaysLow fails on the behavior that goes round x = 0, 1, 2, 3
    let violated = |what: &str, hit: bool| -> Value {
        let (code, v) = check(&[]);
        assert_eq!(code, Some(13), "{what}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{what}: {v}");
        assert_eq!(v["violation"]["property"], "StaysLow", "{what}: {v}");
        assert_eq!(
            v["lasso_trace"]["back_to"]["action"], "Reset",
            "{what}: {v}"
        );
        assert_eq!(v["cache"]["hit"], hit, "{what}: {v}");
        v
    };

    let cold = violated("cold", false);
    let live = files(&cold);
    let own = read(&live);
    let warm = violated("warm", true);
    assert_eq!(warm["lasso_trace"], cold["lasso_trace"], "{warm}");

    let (code, v) = check(&["--skip-liveness"]);
    assert_eq!(code, Some(0), "{v}");
    assert_ne!(v["cache"]["key"], cold["cache"]["key"], "{v}");
    let safety = files(&v);
    for (what, swapped) in [
        ("safety-only code", &safety[..1]),
        ("safety-only code and metadata", &safety[..]),
    ] {
        for (from, to) in swapped.iter().zip(&live) {
            std::fs::copy(from, to).expect("swap a cached file");
        }
        let v = violated(what, false);
        assert_eq!(v["lasso_trace"], cold["lasso_trace"], "{what}: {v}");
        assert!(read(&live) == own, "{what}: the check's own files are back");
        violated(what, true);
    }
}

/// Writes `name`.tla to `dir` with a cfg of its invariant and one, `name`Ok.cfg, of none: two
/// counters up to 2 beside functions of `lens` integers that all change with the counters'
/// sum. Each integer packs in 28 bits, so each two take a word with room left for the counters,
/// and the last word decides the invariant. TLC 2026.11.28 fails `Inv` at depth 4 on the
/// counters' sum 3, after 7 distinct and 8 generated states, and with no invariant finishes with
/// 9 distinct, 13 generated, depth 5
fn write_wide(dir: &Path, name: &str, lens: &[usize]) -> String {
    let vars: Vec<String> = (1..=lens.len()).map(|v| format!("v{v}")).collect();
    let each = |f: &dyn Fn(&str, usize) -> String| -> String {
        (vars.iter().zip(lens))
            .map(|(v, n)| format!("        /\\ {}\n", f(v, *n)))
            .collect()
    };
    let (last, len) = (vars.last().expect("a function"), lens.last().expect("one"));
    let tla = format!(
        "---- MODULE {name} ----\n\
         EXTENDS Naturals\n\
         VARIABLES a, b, {}\n\
         Fill(len, n) == [i \\in 1..len |-> 1000003 * i * n]\n\
         Init == /\\ a = 0 /\\ b = 0\n{}\
         Next == /\\ \\/ a < 2 /\\ a' = a + 1 /\\ b' = b\n           \
         \\/ b < 2 /\\ b' = b + 1 /\\ a' = a\n{}\
         Inv == {last}[{len}] < {}\n====\n",
        vars.join(", "),
        each(&|v, n| format!("{v} = Fill({n}, 0)")),
        each(&|v, n| format!("{v}' = Fill({n}, a' + b')")),
        3 * len * 1_000_003,
    );
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(&spec, tla).expect("write the spec");
    for (cfg, check) in [("", "INVARIANT Inv"), ("Ok", "CHECK_DEADLOCK FALSE")] {
        std::fs::write(
            dir.join(format!("{name}{cfg}.cfg")),
            format!("INIT Init\nNEXT Next\n{check}\n"),
        )
        .expect("write the cfg");
    }
    spec.to_str().expect("a UTF-8 path").to_owned()
}

/// The functions that fill a state to 512 words, the most a compiled search holds
fn words_512() -> Vec<usize> {
    vec![64; 16]
}

/// Models of 70 words, past the 64 the model ABI's drivers and the GPU lowerings once took,
/// and of 512, the most they take, whose last word decides the violation, check on every CPU
/// backend and on Metal to TLC's verdict, counts and trace: the violation with its trace, and
/// the pass
#[test]
fn a_model_past_64_words_runs_on_every_backend_as_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("Wide70", vec![64, 64, 12], 70),
        ("Wide512", words_512(), 512),
    ];
    for (name, lens, words) in cases {
        let spec = write_wide(dir.path(), name, &lens);
        for (cfg, result, code, want) in [
            ("", "violation", 12, (7, 8, 4)),
            ("Ok", "ok", 0, (9, 13, 5)),
        ] {
            let cfg = spec.replace(".tla", &format!("{cfg}.cfg"));
            let mut backends: Vec<(&str, Vec<&str>)> = harness::active_backends(&["jit", "rustc"])
                .into_iter()
                .map(|b| (b, vec!["--cpu", "--cpu-backend", b, "--threads", "2"]))
                .collect();
            if cfg!(all(target_os = "macos", feature = "metal")) {
                backends.push(("metal", vec!["--gpu"]));
            }
            for (backend, flags) in backends {
                let out = run(&[&["check", &spec, &cfg, "--json"][..], &flags].concat());
                let v = json(&out);
                let at = format!("{name} {result} {backend}: {v}");
                let ran = if backend == "metal" {
                    "backend"
                } else {
                    "cpu_backend"
                };
                assert_eq!(v[ran], backend, "{at}");
                assert_eq!(v["result"], result, "{at}");
                assert_eq!(out.status.code(), Some(code), "{at}");
                assert_eq!(counts(&v), want, "{at}");
                let model = v["model"].as_str().expect("a model");
                assert!(model.starts_with(&format!("{words} words, ")), "{at}");
                if result == "ok" {
                    assert!(v["violation"].is_null() && v["trace"].is_null(), "{at}");
                    continue;
                }
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                let trace: Vec<(i64, i64)> = (v["trace"].as_array().expect("a trace").iter())
                    .map(|s| {
                        let of = |x: &str| s["vars"][x].as_i64().expect("a counter");
                        (of("a"), of("b"))
                    })
                    .collect();
                assert_eq!(trace, [(0, 0), (1, 0), (2, 0), (2, 1)], "{at}");
            }
        }
    }
}

/// Functions over 140, 1,024 and 1,030 keys, the last of which decides the violation, check on
/// every CPU backend and by default to TLC's verdict, counts and trace
#[test]
fn a_function_over_64_keys_runs_on_every_backend_as_tlc() {
    for backend in crate::harness::active_backends(&["jit", "rustc", "interp", "auto", AUTO_COLD]) {
        let spec = ["tests/specs/Width.tla", "tests/specs/Width.cfg"];
        let flags = [
            "--int-bits",
            "32",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        let v = json(&run(&[&["check"], &spec[..], &flags].concat()));
        assert_eq!(v["result"], "ok", "Width {backend}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "Width {backend}: {v}");
    }
    // TLC: Inv violated with x[1] = 2 and x[last] = 1 after 8 generated, 7 distinct, at depth
    // 4; and with no invariant 13 generated, 9 distinct, depth 5
    for (spec, last) in [("WideTrace", 139), ("WideMax", 1023)] {
        let tla = format!("tests/specs/{spec}.tla");
        for (cfg, result, code, want) in [
            (spec.to_owned(), "violation", 12, (7, 8, 4)),
            (format!("{spec}Ok"), "ok", 0, (9, 13, 5)),
        ] {
            let cfg = format!("tests/specs/{cfg}.cfg");
            let args = ["check", &tla, &cfg, "--int-bits", "32", "--cpu", "--json"];
            for backend in
                crate::harness::active_backends(&["jit", "rustc", "interp", "auto", AUTO_COLD])
            {
                let out = run(&[&args[..], &["--cpu-backend", backend]].concat());
                let v = json(&out);
                assert_eq!(out.status.code(), Some(code), "{cfg} {backend}: {v}");
                if !matches!(backend, "auto" | AUTO_COLD) {
                    assert_eq!(v["cpu_backend"], backend, "{cfg} {backend}: {v}");
                }
                assert_eq!(v["result"], result, "{cfg} {backend}: {v}");
                assert_eq!(counts(&v), want, "{cfg} {backend}: {v}");
                let ends: Vec<(i64, i64)> = (v["trace"].as_array().into_iter().flatten())
                    .map(|s| {
                        let at = |i: usize| s["vars"]["x"][i].as_i64().expect("an entry");
                        (at(0), at(last))
                    })
                    .collect();
                let trace: &[(i64, i64)] = match result {
                    "ok" => &[],
                    _ => &[(0, 0), (1, 0), (2, 0), (2, 1)],
                };
                assert_eq!(ends, trace, "{cfg} {backend}: {v}");
            }
        }
    }
}

/// A 512-word model runs in `--compact` and `--compact --spill` without reserving gigabytes
/// for a tiny level's candidate buffer, matching TLC's 9 distinct, 13 generated, depth 5
#[test]
fn a_512_word_model_runs_in_compact_and_spill_modes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = write_wide(dir.path(), "Wide512", &words_512());
    let cfg = spec.replace(".tla", "Ok.cfg");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("utf-8");
    let wide_max = ("tests/specs/WideMax.tla", "tests/specs/WideMaxOk.cfg");
    for (backend, (spec, cfg)) in crate::harness::active_backends(&["jit", "rustc"])
        .into_iter()
        .flat_map(|backend| [(&*spec, &*cfg), wide_max].map(|model| (backend, model)))
    {
        for mode in [
            &["--compact", "16", "--slots", "128"][..],
            &[
                "--compact",
                "16",
                "--slots",
                "128",
                "--spill",
                spill,
                "--spill-ram",
                "64M",
            ],
        ] {
            let _ = std::fs::remove_dir_all(spill);
            let args = [
                &[
                    "check",
                    spec,
                    cfg,
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "1",
                    "--json",
                ][..],
                mode,
            ]
            .concat();
            let out = run(&args);
            let v = json(&out);
            let model = v["model"].as_str().unwrap_or_default();
            assert!(
                spec == wide_max.0 || model.starts_with("512 words, "),
                "{spec} {backend} {mode:?}: {v}"
            );
            assert_eq!(out.status.code(), Some(0), "{spec} {backend} {mode:?}: {v}");
            assert_eq!(v["cpu_backend"], backend, "{spec} {backend} {mode:?}: {v}");
            assert_eq!(counts(&v), (9, 13, 5), "{spec} {backend} {mode:?}: {v}");
        }
    }
}

/// A model wider than the 512 words the single LIR ABI takes goes to the tier-0
/// interpreter under `auto`; explicit `--cpu-backend jit` and `--cpu-backend rustc`
/// both refuse it before compiling anything
#[test]
fn a_model_past_the_abi_width_goes_to_the_interpreter() {
    let args = PAST_WIDTH;
    let out = tier0(&args)
        .env("WARPSPEC_TIER0_MAX_STATES", "1")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(counts(&v), (3, 3, 3), "TLC's counts: {v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(v["compile"]["reason"], "layout_limit", "{v}");
    let reason = v["tier0"]["reason"].as_str().expect("why it was declined");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[&args[..], &["--cpu-backend", backend]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        assert_eq!(v["error"]["message"], reason, "{backend}: {v}");
    }
}

/// The JIT runs only the exact code it cached: a file that is cut short, altered by a byte or
/// another model's is compiled again, and one that is no code of warpspec's is left alone. The
/// answer stays TLC's
#[test]
fn the_jit_requires_the_generators_matching_module() {
    let cache = tempfile::tempdir().expect("temp dir");
    let check = |spec: &str, code: i32, tlc: (u64, u64, u64), hit: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_TIER0", "off")
            .args(["check", spec, "--cpu", "--cpu-backend", "jit", "--json"])
            .arg("--cache-dir")
            .arg(cache.path())
            .env_remove("WARPSPEC_CACHE_DIR")
            .current_dir(repo())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(code), "{spec}: {v}");
        assert_eq!(counts(&v), tlc, "{spec}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{spec}: {v}");
        assert_eq!(v["cache"]["hit"], hit, "{spec}: {v}");
        let dir = Path::new(v["cache"]["dir"].as_str().expect("a dir")).to_path_buf();
        let key = v["cache"]["key"].as_str().expect("a key").to_string();
        dir.join(format!("{key}.wscode"))
    };
    let nest = "specs/regress/InternActionNest.tla";
    let own = |hit: bool| check(nest, 0, (158, 727, 8), hit);
    let path = own(false);
    let code = std::fs::read(&path).expect("the cached code");
    own(true);
    let other = check("specs/regress/ViewHistory.tla", 0, (4, 7, 4), false);
    let other = std::fs::read(other).expect("the other model's code");
    let mut altered = code.clone();
    altered[code.len() / 2] ^= 0xff;
    for (what, bytes) in [
        ("cut short", &code[..code.len() - 1]),
        ("altered", &altered),
        ("another model's", &other),
    ] {
        std::fs::write(&path, bytes).expect("damage the code");
        own(false);
        let left = std::fs::read(&path).expect("the cached code");
        assert!(left == code, "{what}: the model's own code is back");
        own(true);
    }
    for foreign in [&[][..], b"not the code"] {
        std::fs::write(&path, foreign).expect("put another file there");
        for _ in 0..2 {
            own(false);
            assert_eq!(std::fs::read(&path).expect("the other file"), foreign);
        }
    }
    std::fs::write(&path, &code).expect("put the code back");
    own(true);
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

/// Checkpoints saved by the retired pre-LIR emitter (master 6c8d40c5) are refused cleanly
/// by their format version instead of corruptly resumed; current checkpoints resume
/// across every CPU backend (`checkpoints_resume_under_every_cpu_backend`)
#[test]
fn a_checkpoint_master_saved_is_refused() {
    let dir = fresh_dir("checkpoint-master");
    std::fs::create_dir_all(&dir).expect("dir");
    let cases = [
        ("RecoverLine", "c48517939f1742c6"),
        ("GapLine", "b7f478664f091d22"),
    ];
    for (name, hash) in cases {
        let saved = repo().join("tests/specs/master-checkpoint").join(name);
        let manifest: Value =
            serde_json::from_slice(&std::fs::read(saved.join("manifest.json")).expect("manifest"))
                .expect("manifest json");
        assert_eq!(manifest["identity"]["source_hash"], hash, "{name}");
        let (spec, cfg) = (
            format!("tests/specs/{name}.tla"),
            format!("tests/specs/{name}.cfg"),
        );
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let copy = dir.join(format!("{name}-{backend}"));
            copy_checkpoint(&saved, &copy);
            let out = run(&[
                "check",
                &spec,
                &cfg,
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--slots",
                "128",
                "--recover",
                copy.to_str().expect("utf-8 path"),
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{name} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
            assert_eq!(v["error"]["kind"], "runner", "{name} {backend}: {v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("checkpoint format version 1")),
                "{name} {backend}: {v}"
            );
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
        }
    }
}

/// A checkpoint names the generated model, not how it was compiled: one saved under jit or
/// rustc resumes under each of them and under auto to the uninterrupted run's counts. The
/// model is 18 words, which the model ABI's drivers pad to 20 and rustc's runner does not,
/// and the rustc runner's manifest orders its keys as the zero-rustc runner's does not
#[test]
fn checkpoints_resume_under_every_cpu_backend() {
    let dir = fresh_dir("checkpoint-backends");
    std::fs::create_dir_all(&dir).expect("dir");
    std::fs::write(
        dir.join("Wide18.tla"),
        "---- MODULE Wide18 ----\nEXTENDS Naturals\nVARIABLE x\n\
         Init == x = [i \\in 1..36 |-> 0]\n\
         Next == \\E i \\in 1..3 : x[i] < 2000000000 /\\\n           \
         x' = [x EXCEPT ![i] = @ + 1000000001]\n====\n",
    )
    .expect("write spec");
    std::fs::write(
        dir.join("Wide18.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write cfg");
    let spec = dir.join("Wide18.tla");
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
    for saved in crate::harness::active_backends(&["jit", "rustc"]) {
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
            manifest["identity"]["state_words"], 18,
            "{saved}: {manifest}"
        );
        for resume in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
            let runs = if resume == "auto" { "jit" } else { resume };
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

/// A checkpoint saved by the retired pre-LIR emitter (3b56af78) is refused cleanly by its format
/// version on every CPU backend
#[test]
fn a_checkpoint_from_before_the_fault_flags_is_refused() {
    let dir = fresh_dir("checkpoint-v021");
    std::fs::create_dir_all(&dir).expect("dir");
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/CheckpointV021");
    let spec = fixture.join("Wide17.tla");
    let spec = spec.to_str().expect("utf-8 path");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let copy = dir.join(format!("to-{backend}"));
        copy_checkpoint(&fixture.join("saved"), &copy);
        let out = warpspec(&[
            "check",
            spec,
            "--cpu",
            "--int-bits",
            "32",
            "--cpu-backend",
            backend,
            "--recover",
            copy.to_str().expect("utf-8 path"),
            "--json",
        ])
        .output()
        .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "runner", "{backend}: {v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("checkpoint format version 1")),
            "{backend}: {v}"
        );
        assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
    }
}

/// The default CPU backend runs every mode on the Cranelift JIT when it can lower the model, or
/// on the interpreter where the spec's prints follow each step in TLC's order, so no
/// flag quietly builds the rustc runner with cargo
#[test]
fn auto_runs_every_mode_without_cargo() {
    let dir = tempfile::tempdir_in(target()).expect("temp dir");
    let d = |f: &str| dir.path().join(f).to_string_lossy().into_owned();
    let (dot, ck) = (d("a.dot"), d("ck"));
    let sym = "specs/regress/SymConstraint.tla";
    let live = "specs/regress/LiveCounter.tla";
    let cases: [(&str, Vec<&str>, &str); 12] = [
        ("safety", vec![sym], "jit"),
        ("liveness", vec![live], "jit"),
        (
            "symmetric liveness",
            vec!["specs/regress/SymLive.tla", "specs/regress/SymLiveLive.cfg"],
            "jit",
        ),
        ("simulate", vec![sym, "--simulate", "--depth", "20"], "jit"),
        ("coverage", vec![sym, "--coverage"], "jit"),
        ("dump-dot", vec![sym, "--dump-dot", &dot], "jit"),
        ("int-bits", vec![sym, "--int-bits", "32"], "jit"),
        ("dfid", vec![sym, "--dfid", "5"], "jit"),
        ("checkpoint", vec![sym, "--checkpoint", &ck], "jit"),
        ("continue", vec![sym, "--continue"], "jit"),
        ("skip-liveness", vec![live, "--skip-liveness"], "jit"),
        (
            "PrintT",
            vec!["specs/regress/RuntimePrintPruned.tla"],
            "interp",
        ),
    ];
    for (what, args, runs) in cases {
        let out = run(&[
            &["check"][..],
            &args,
            &["--cpu", "--cpu-backend", "auto", "--json"],
        ]
        .concat());
        let v = json(&out);
        assert_eq!(v["cpu_backend"], runs, "{what}: {v}");
    }
}

/// A pruned state's sequence of variable-domain maps prints as TLC prints it (`java tlc2.TLC
/// -workers 1`) on both CPU backends, where the JIT once printed no trace at all
#[test]
fn a_pruned_sequence_of_maps_prints_in_its_trace() {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            "tests/specs/PrunedSeqMaps.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        let states: Vec<&str> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("{backend}: a trace: {v}"))
            .iter()
            .map(|t| t["tla"]["s"].as_str().expect("s"))
            .collect();
        assert_eq!(
            states,
            ["<<>>", "<<[a |-> 0]>>", "<<[a |-> 0], [a |-> 1, b |-> 1]>>"],
            "{backend}: {v}"
        );
        assert_eq!(v["trace"][2]["pruned"], true, "{backend}: {v}");
    }
}

/// TLCGet, TLCSet, Print and PrintT run as the CPU explores states, printing what TLC prints
/// (`java tlc2.TLC -workers 1` on each fixture) in its order and with its counts
mod runtime_builtins {
    use super::*;

    /// The backends that run a spec's effects, in TLC's order. The compiled ones decline them
    const ORDERED: [&str; 2] = ["interp", AUTO_COLD];

    /// A fixture, its distinct, generated and depth counts, and what it prints
    type Case = (&'static str, (u64, u64, u64), &'static [&'static str]);

    fn check(spec: &str, extra: &[&str]) -> (Output, Value) {
        let path = format!("specs/regress/{spec}.tla");
        let out = run(&[&["check", path.as_str(), "--json"][..], extra].concat());
        let v = json(&out);
        (out, v)
    }

    /// Checks a fixture as the default backend does cold, which answers as TLC does
    fn auto(spec: &str, extra: &[&str]) -> (Output, Value) {
        check(
            spec,
            &[&["--cpu", "--cpu-backend", AUTO_COLD][..], extra].concat(),
        )
    }

    /// Asserts that the compiled search asked for by name declines a fixture that prints
    /// nothing at startup
    fn declines(spec: &str, extra: &[&str], why: Decline) {
        let path = format!("specs/regress/{spec}.tla");
        assert_compiled_declines(&[&[path.as_str()][..], extra].concat(), why, &[]);
    }

    fn prints(v: &Value) -> Vec<&str> {
        v["prints"]
            .as_array()
            .expect("prints")
            .iter()
            .map(|p| p.as_str().expect("a printed line"))
            .collect()
    }

    /// What TLC prints for RuntimePrint: a line per print, and the 30-element tuple wrapped
    /// at 80 columns as TLC's pretty printer wraps it
    fn runtime_print_tlc() -> Vec<String> {
        let mut want = Vec::new();
        for x in 0..2 {
            want.push("\"pre\"".to_string());
            want.push(format!(
                "<<\"A\", {x}, {{{x}, 7}}, [a |-> {x}, b |-> \"s\"]>>"
            ));
            want.push(format!("{}  \"val\"", x + 1));
            want.push("<< 1000,".to_string());
            want.extend((2..30).map(|i| format!("   {},", i * 1000)));
            want.push("   30000 >>".to_string());
        }
        want.push("\"pre\"".to_string());
        want
    }

    #[test]
    fn prints_and_counts_match_tlc() {
        let level = [
            "<<\"init\", 0>>",
            "<<\"con\", 0, 1>>",
            "<<\"inv\", 0, 1>>",
            "<<\"next\", 0, 1>>",
            "<<\"con\", 1, 2>>",
            "<<\"inv\", 1, 2>>",
            "<<\"next\", 1, 2>>",
            "<<\"con\", 2, 3>>",
            "<<\"inv\", 2, 3>>",
            "<<\"next\", 2, 3>>",
            "<<\"con\", 3, 4>>",
            "<<\"inv\", 3, 4>>",
        ];
        let print = runtime_print_tlc();
        let registers = ["<<0, 10>>", "<<1, 11>>", "<<2, 13>>"];
        let (out, v) = auto("RuntimeLevel", &["--threads", "1"]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 4, 3), "{v}");
        assert_eq!(prints(&v), level, "{v}");
        declines("RuntimeLevel", &[], Decline::Effect);

        let (out, v) = auto("RuntimePrint", &["--threads", "1"]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(prints(&v), print, "{v}");
        declines("RuntimePrint", &[], Decline::Effect);

        // TLCSet keeps TLC's one-worker order however many threads the check is given
        for threads in ["1", "4"] {
            let (out, v) = auto("RuntimeRegisters", &["--threads", threads]);
            assert_eq!(out.status.code(), Some(0), "{threads}: {v}");
            assert_eq!(counts(&v), (4, 4, 4), "{threads}: {v}");
            assert_eq!(prints(&v), registers, "{threads}: {v}");
        }
        declines("RuntimeRegisters", &[], Decline::Effect);
    }

    /// A successor is checked against the registers as Next leaves them when it generates it:
    /// Fan sets register 0 to `x` before building `x`'s successors, and a later state's TLCSet
    /// must not pass the violation at `x = 600, y = 1` (TLC 2026.11.28: exit 12 there with 4397
    /// generated, 4397 distinct and 3796 left on the queue, at depth 2)
    #[test]
    fn a_successor_is_checked_with_the_registers_it_was_generated_under() {
        let spec = "tests/specs/RuntimeChunks.tla";
        for sizing in [&[][..], &["--slots", "1048576"][..]] {
            let args = [
                &["check", spec, "--cpu", "--cpu-backend", AUTO_COLD, "--json"][..],
                sizing,
            ]
            .concat();
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{sizing:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{sizing:?}: {v}");
            assert_eq!(counts(&v), (4397, 4397, 2), "{sizing:?}: {v}");
            assert_eq!(closing(&v)["queue"], 3796, "{sizing:?}: {v}");
            let trace: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| {
                    let action = s["action"].as_str().expect("an action");
                    (action, s["vars"]["x"].as_u64(), s["vars"]["y"].as_u64())
                })
                .collect();
            assert_eq!(
                trace,
                [
                    ("Initial predicate", Some(600), Some(0)),
                    ("Fan", Some(600), Some(1))
                ],
                "{sizing:?}: {v}"
            );
            assert_compiled_declines(&[&[spec][..], sizing].concat(), Decline::Effect, &[]);
        }
    }

    /// Each successor's CONSTRAINT and invariant prints come as Next generates it, and a
    /// successor the CONSTRAINT prunes is still checked
    #[test]
    fn print_order_follows_tlc() {
        let tlc = [
            "<<\"con\", 0>>",
            "<<\"inv\", 0>>",
            "<<\"A\", 0>>",
            "<<\"con\", 1>>",
            "<<\"inv\", 1>>",
            "<<\"B\", 0>>",
            "<<\"con\", 2>>",
            "<<\"inv\", 2>>",
            "<<\"A\", 1>>",
            "<<\"con\", 2>>",
            "<<\"B\", 1>>",
            "<<\"con\", 3>>",
            "<<\"inv\", 3>>",
            "<<\"A\", 2>>",
            "<<\"B\", 2>>",
        ];
        let (out, v) = auto("RuntimePrintOrder", &["--threads", "1"]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 5, 2), "{v}");
        assert_eq!(prints(&v), tlc, "{v}");
        declines("RuntimePrintOrder", &[], Decline::Effect);
    }

    /// A runtime interval's bounds are evaluated once per membership test, so `Print` in a
    /// bound prints once per state, as TLC prints it
    #[test]
    fn interval_bounds_print_once_as_tlcs_do() {
        let tlc = ["\"lower\"  0", "\"lower\"  1", "\"lower\"  2"];
        for backend in ORDERED {
            let one = ["--cpu", "--cpu-backend", backend, "--threads", "1"];
            let (_, v) = check("RuntimeIntervalPrint", &one);
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
            assert_eq!(prints(&v), tlc, "{backend}");
        }
        declines("RuntimeIntervalPrint", &[], Decline::Effect);
    }

    /// EWD998ChanID's bound, `TLCGet("level") < 8`, fails at the 8th state of the behavior as
    /// an INVARIANT, with TLC's trace, and bounds the search as a CONSTRAINT
    #[test]
    fn a_level_bound_fails_or_prunes_where_tlcs_does() {
        let (out, v) = auto("RuntimeLevelBound", &[]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let trace = v["trace"].as_array().expect("trace");
        assert_eq!(trace.len(), 8, "{v}");
        assert_eq!(
            (&trace[7]["vars"]["tok"], &trace[7]["vars"]["round"]),
            (&1.into(), &2.into()),
            "{v}"
        );
        // TLC 2026.11.28 stops at 8 generated, 8 distinct, 0 queued, depth 8
        assert_eq!(counts(&v), (8, 8, 8), "{v}");
        assert_eq!(closing(&v)["queue"], 0, "{v}");
        declines("RuntimeLevelBound", &[], Decline::Effect);

        let cfg = ["specs/regress/RuntimeLevelBoundCon.cfg"];
        let (out, v) = auto("RuntimeLevelBound", &cfg);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (7, 8, 7), "{v}");
        declines("RuntimeLevelBound", &cfg, Decline::Effect);
    }

    /// Registers and the level read as TLC reads them: an IF whose THEN arm writes the register
    /// it tests takes one arm, an action whose guard fails writes nothing, a primed level is
    /// the successor's, and Init's writes reach each initial state's CONSTRAINT as TLC checks it
    #[test]
    fn registers_and_levels_read_as_tlcs_do() {
        // the spec, its distinct, generated and depth, and what TLC prints
        let cases: [Case; 3] = [
            (
                "RuntimeRegisterIf",
                (4, 4, 4),
                &["<<0, 0>>", "<<1, 1>>", "<<3, 0>>", "<<4, 1>>"],
            ),
            (
                "RuntimeLevelPrimed",
                (4, 4, 4),
                &["<<0, 0>>", "<<1, 21>>", "<<2, 32>>", "<<3, 43>>"],
            ),
            (
                "RuntimeInitRegister",
                (3, 6, 1),
                &[
                    "<<\"con\", 0, 0>>",
                    "<<\"con\", 1, 1>>",
                    "<<\"con\", 2, 2>>",
                    "<<\"con\", 0, 2>>",
                    "<<\"con\", 1, 2>>",
                    "<<\"con\", 2, 2>>",
                ],
            ),
        ];
        for (spec, want, printed) in cases {
            let (out, v) = auto(spec, &[]);
            assert_eq!(out.status.code(), Some(0), "{spec}: {v}");
            assert_eq!(counts(&v), want, "{spec}: {v}");
            assert_eq!(prints(&v), printed, "{spec}: {v}");
            declines(spec, &[], Decline::Effect);
        }
    }

    /// An invariant on a register each expansion adds to fails at the state TLC checks after
    /// the third expansion, and the trace, rebuilt by exploring again, leads to that state
    #[test]
    fn a_register_failure_traces_to_the_state_tlc_fails() {
        let (out, v) = auto("RuntimeRegisterTrace", &[]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), (5, 7, 3), "{v}");
        assert_eq!(
            steps(&v),
            [("Initial predicate", 0), ("B", 2), ("B", 4)],
            "{v}"
        );
        declines("RuntimeRegisterTrace", &[], Decline::Effect);
    }

    /// A model only whose Init calls TLCSet still writes the registers: the generator keeps it
    /// off the GPU, the searches that would check it out of TLC's order, or resume it without
    /// its registers, refuse it, and it runs on one worker, which the report says
    #[test]
    fn an_init_only_tlcset_still_marks_a_register_writer() {
        let dir = tempfile::tempdir().expect("temp dir");
        let ck = dir.path().join("ck");
        let ck = ck.to_str().expect("utf-8 path");
        for (extra, want) in [
            (&["--compact", "4096"][..], "unsupported effect: "),
            (
                &["--dfid", "10"][..],
                "TLC cannot access worker registers before the DFID worker starts",
            ),
            (&["--recover", ck][..], "unsupported effect: "),
        ] {
            let (out, v) = check("RuntimeInitSet", &[&["--cpu"][..], extra].concat());
            assert_stopped(&format!("{extra:?}"), &out, &v, ("generation", want));
            assert_eq!(v["error"]["reason"], "unsupported", "{extra:?}: {v}");
        }

        let (out, v) = check("RuntimeInitSet", &["--cpu", "--threads", "4"]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(v["threads"], 1, "{v}");
    }

    /// A register that only Init sets keeps the model off the GPU: the finalizers need it, and
    /// the Init that sets it and the invariant that reads it are named where they do
    #[test]
    fn an_init_only_tlcset_is_kept_off_the_gpu() {
        let v = gpu_report(
            "specs/regress/RuntimeInitSet.tla",
            "specs/regress/RuntimeInitSet.cfg",
        );
        assert_eq!(v["eligible"], false, "{v}");
        let blockers = v["blockers"].as_array().expect("blockers");
        assert!(
            blockers
                .iter()
                .any(|b| b["reason"] == "finalizers need registers"),
            "{v}"
        );
        let placed: Vec<(&str, &str, u64, u64)> = blockers
            .iter()
            .filter(|b| !b["location"].is_null())
            .map(|b| {
                (
                    b["kind"].as_str().expect("kind"),
                    b["subject"]["name"].as_str().expect("name"),
                    b["location"]["line"].as_u64().expect("line"),
                    b["location"]["column"].as_u64().expect("column"),
                )
            })
            .collect();
        assert_eq!(
            placed,
            [
                ("cpu_only_builtin", "TLCSet", 6, 18),
                ("cpu_only_builtin", "TLCGet", 8, 8)
            ],
            "{v}"
        );
    }

    /// A register an ASSUME sets is where Init and the search start from
    #[test]
    fn an_assume_seeds_the_registers_the_search_reads() {
        let (out, v) = auto("RuntimeAssumeRegister", &[]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(prints(&v), ["<<5, 5>>", "<<6, 5>>"], "{v}");
        declines("RuntimeAssumeRegister", &[], Decline::Effect);
    }

    /// A definition at constant level prints once, when TLC computes it at startup, though
    /// an invariant, a constraint and Next read it on every state. Startup runs before a
    /// backend is chosen, so a compiled search that declines keeps its prints
    #[test]
    fn a_constant_definition_prints_once_at_startup() {
        let startup = ["\"c\"  2", "\"p\"", "<<\"inv\", 2>>", "\"con\""];
        let (out, v) = auto("RuntimeConstPrint", &[]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(
            prints(&v),
            [&startup[..], &["<<\"d\", 0>>  0", "<<\"d\", 1>>  1"]].concat(),
            "{v}"
        );
        assert_compiled_declines(
            &["specs/regress/RuntimeConstPrint.tla"],
            Decline::Effect,
            &startup,
        );
    }

    /// The steps of a trace, as (action, x)
    fn steps(v: &Value) -> Vec<(&str, u64)> {
        v["trace"]
            .as_array()
            .expect("trace")
            .iter()
            .map(|t| {
                let action = t["action"].as_str().expect("action");
                (action, t["vars"]["x"].as_u64().expect("x"))
            })
            .collect()
    }

    /// An effect runs only where TLC evaluates it: a CONSTRAINT's TLCSet or register read
    /// after a false conjunct does not, and a TLCSet before a FALSE guard, in Init or an
    /// action, does
    #[test]
    fn effects_follow_tlcs_short_circuits() {
        let cases: [Case; 5] = [
            (
                "RuntimeConstraintGuard",
                (3, 5, 3),
                &[
                    "<<\"next\", 0, 0>>",
                    "<<\"next\", 0, 2>>",
                    "<<\"next\", 2, 2>>",
                    "<<\"next\", 2, 4>>",
                ],
            ),
            (
                "RuntimeEffectBeforeFalse",
                (3, 3, 3),
                &["<<0, 1>>", "<<1, 1>>"],
            ),
            ("RuntimeFalseBranchWrite", (2, 2, 2), &[]),
            ("RuntimeConstraintOrder", (4, 4, 4), &[]),
            ("RuntimeInitFalseWrite", (3, 4, 3), &[]),
        ];
        for (spec, want, printed) in cases {
            let (out, v) = auto(spec, &[]);
            assert_eq!(out.status.code(), Some(0), "{spec}: {v}");
            assert_eq!(counts(&v), want, "{spec}: {v}");
            assert_eq!(prints(&v), printed, "{spec}: {v}");
            declines(spec, &[], Decline::Effect);
        }

        // the register is read only after a conjunct no state passes, so the compiled search
        // never needs its order
        for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
            let (out, v) = check(
                "RuntimeConstraintRead",
                &["--cpu", "--cpu-backend", backend],
            );
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
            assert!(prints(&v).is_empty(), "{backend}: {v}");
        }
    }

    /// The search stops at the first violation, as TLC's does, so nothing after it prints;
    /// trace recovery and the call-stack replay repeat Next's prints, and a trace
    /// step a sibling's register write enables is named as TLC names it
    #[test]
    fn a_failure_prints_and_traces_as_tlcs_does() {
        for backend in ORDERED {
            let args = ["--cpu", "--cpu-backend", backend, "--threads", "1"];
            let (out, v) = check("RuntimeStopAtViolation", &args);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(
                prints(&v),
                ["<<\"inv\", 0>>", "<<\"inv\", 10>>", "<<\"inv\", 1>>"],
                "{backend}"
            );
            assert_eq!(
                steps(&v),
                [("Initial predicate", 0), ("A", 1)],
                "{backend}: {v}"
            );

            let (out, v) = check("RuntimeFirstViolation", &args);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "IB", "{backend}: {v}");
            assert!(prints(&v).is_empty(), "{backend}: {v}");
            assert_eq!(
                steps(&v),
                [("Initial predicate", 0), ("A", 1)],
                "{backend}: {v}"
            );

            // a deadlock later in the level the violation stopped is never reached
            let (out, v) = check("RuntimeViolationFirst", &args);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
            assert_eq!(prints(&v), ["<<\"next\", 0>>"; 3], "{backend}");
            assert_eq!(
                steps(&v),
                [("Initial predicate", 0), ("Next", 2)],
                "{backend}: {v}"
            );

            let (out, v) = check("RuntimeErrorPrint", &args);
            assert_eq!(out.status.code(), Some(14), "{backend}: {v}");
            assert_eq!(
                prints(&v),
                [0, 1, 0, 0, 1].map(|x| format!("<<\"n\", {x}>>")),
                "{backend}"
            );

            // naming the failing action reads TLCGet("level") at the failing state's level
            let (out, v) = check("RuntimeErrorLevel", &args);
            assert_eq!(out.status.code(), Some(14), "{backend}: {v}");
            assert_eq!(
                steps(&v),
                [("Initial predicate", 0), ("Next", 1)],
                "{backend}: {v}"
            );

            let (out, v) = check("RuntimeTraceSibling", &args);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(
                steps(&v),
                [("Initial predicate", 0), ("B", 1), ("B", 2), ("B", 3)],
                "{backend}: {v}"
            );

            // TLC's error names the state that reaches TLCSet(-1, 0), the initial one, and
            // TLCSet raises it as the TLC module's EvalException: TLC 2026.11.28 exits 255
            let (out, v) = check("RuntimeRegisterNegative", &args);
            assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
            assert_eq!(steps(&v), [("Initial predicate", 0)], "{backend}: {v}");
        }
        for (spec, why) in [
            ("RuntimeStopAtViolation", Decline::Effect),
            ("RuntimeFirstViolation", Decline::Effect),
            ("RuntimeViolationFirst", Decline::Effect),
            ("RuntimeErrorPrint", Decline::Effect),
            ("RuntimeErrorLevel", Decline::EffectReached),
            ("RuntimeTraceSibling", Decline::Effect),
            ("RuntimeRegisterNegative", Decline::EffectReached),
        ] {
            declines(spec, &[], why);
        }
    }

    /// TLC checks each initial state before Init finds the next, checks the invariants on a
    /// successor a CONSTRAINT or ACTION_CONSTRAINT prunes, and evaluates the
    /// ACTION_CONSTRAINT only on a successor the CONSTRAINT keeps. Registers written in one of
    /// these and read in another follow that order: every exit code, count, print and trace is
    /// TLC's
    #[test]
    fn registers_cross_init_and_its_checks_in_tlcs_order() {
        struct Case {
            spec: &'static str,
            code: i32,
            /// The failing invariant and the values of x on its trace
            violated: Option<(&'static str, &'static [&'static str])>,
            /// Distinct, generated and depth, where TLC prints them
            counts: Option<(u64, u64, u64)>,
            prints: &'static [&'static str],
        }
        let case = |spec, code, violated, counts, prints| Case {
            spec,
            code,
            violated,
            counts,
            prints,
        };
        for case in [
            case(
                "RuntimeInitInvRegister",
                0,
                None,
                Some((5, 5, 3)),
                &[
                    "<<\"inv\", 0, 10>>",
                    "<<\"inv\", 1, 11>>",
                    "<<\"inv\", 2, 11>>",
                    "<<\"inv\", 3, 11>>",
                    "<<\"inv\", 4, 11>>",
                ],
            ),
            // Inv fails on x = 0 before Init's next state writes register 1
            case("RuntimeInitExists", 12, Some(("Inv", &["0"])), None, &[]),
            case(
                "RuntimeInitConRegister",
                0,
                None,
                Some((2, 4, 1)),
                &["<<\"init\", 0, 0>>", "<<\"init\", 1, 10>>"],
            ),
            case("RuntimeInitPruned", 0, None, Some((2, 4, 1)), &[]),
            case(
                "RuntimePrunedInvariant",
                12,
                Some(("Inv", &["0", "1"])),
                Some((1, 2, 1)),
                &[],
            ),
            case("RuntimeInitKeptInvSet", 0, None, Some((2, 4, 1)), &[]),
            case("RuntimeActionConstraintSet", 0, None, Some((1, 2, 1)), &[]),
        ] {
            let Case { spec, .. } = case;
            let path = format!("tests/specs/{spec}.tla");
            let out = run(&[
                "check",
                &path,
                "--cpu",
                "--cpu-backend",
                AUTO_COLD,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(case.code), "{spec}: {v}");
            assert_eq!(prints(&v), case.prints, "{spec}: {v}");
            if let Some(want) = case.counts {
                assert_eq!(counts(&v), want, "{spec}: {v}");
            }
            let Some((invariant, states)) = case.violated else {
                assert_eq!(v["result"], "ok", "{spec}: {v}");
                continue;
            };
            assert_eq!(v["violation"]["property"], invariant, "{spec}: {v}");
            let xs: Vec<&str> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["tla"]["x"].as_str().expect("x"))
                .collect();
            assert_eq!(xs, states, "{spec}: {v}");
        }

        // no compiled search fixes the order the registers are read in, so one asked for by
        // name declines
        for (spec, why) in [
            ("RuntimeInitInvRegister", Decline::Effect),
            ("RuntimeInitConRegister", Decline::Effect),
            ("RuntimeInitPruned", Decline::Effect),
            ("RuntimeInitKeptInvSet", Decline::CheckWrite),
            ("RuntimeActionConstraintSet", Decline::Effect),
        ] {
            let path = format!("tests/specs/{spec}.tla");
            assert_compiled_declines(&[&path], why, &[]);
        }
    }

    /// Next reaches `x = 1`, which breaks Safe, only through the register an invariant wrote on
    /// a pruned successor. TLC fails to rebuild that step and prints a trace of `x = 0` alone,
    /// where Safe holds, so it is no counterexample. The check must give both states
    #[test]
    fn a_register_written_in_an_invariant_does_not_publish_a_partial_trace() {
        let spec = "tests/specs/RuntimeBoundInvariantSet.tla";
        assert_compiled_declines(&[spec], Decline::Effect, &[]);

        let out = run(&["check", spec, "--cpu", "--cpu-backend", AUTO_COLD, "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Safe", "{v}");
        let xs: Vec<&str> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["tla"]["x"].as_str().expect("x"))
            .collect();
        assert_eq!(xs, ["0", "1"], "{v}");
    }

    /// A model whose Next prints checks the invariants on a successor the CONSTRAINT prunes,
    /// then prints each step again on both TLC trace walks, through the matching branch
    #[test]
    fn a_printing_next_checks_its_pruned_successors() {
        let cases: [(&str, &[&str], &str); 2] = [
            (
                "RuntimePrintPruned",
                &[
                    "<<\"step\", 0>>",
                    "<<\"step\", 1>>",
                    "<<\"step\", 0>>",
                    "<<\"step\", 1>>",
                    "<<\"step\", 0>>",
                    "<<\"step\", 1>>",
                ],
                "x = 2",
            ),
            (
                "RuntimePrintPrunedFamily",
                &[
                    "<<\"step\", 0, 1>>",
                    "<<\"step\", 0, 2>>",
                    "<<\"step\", 1, 1>>",
                    "<<\"step\", 1, 2>>",
                    // each recovery finds x = 1 on the first branch but x = 3 on the second
                    "<<\"step\", 0, 1>>",
                    "<<\"step\", 1, 1>>",
                    "<<\"step\", 1, 2>>",
                    "<<\"step\", 0, 1>>",
                    "<<\"step\", 1, 1>>",
                    "<<\"step\", 1, 2>>",
                ],
                "x = 3",
            ),
        ];
        // a CONSTRAINT that writes a register prunes x = 1, where TLC still checks Safe
        let written = "tests/specs/RuntimeConstraintPrunedCheck.tla";
        assert_compiled_declines(&[written], Decline::Effect, &[]);
        for backend in ORDERED {
            let out = run(&[
                "check",
                written,
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Safe", "{backend}: {v}");
            assert_eq!(v["trace"][1]["tla"]["x"], "1", "{backend}: {v}");
        }
        for (spec, printed, last) in cases {
            declines(spec, &[], Decline::Effect);
            for backend in ORDERED {
                let (out, v) = check(spec, &["--cpu", "--cpu-backend", backend]);
                assert_eq!(out.status.code(), Some(12), "{spec} {backend}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{spec} {backend}: {v}");
                assert_eq!(prints(&v), printed, "{spec} {backend}: {v}");
                let trace = v["trace"].as_array().expect("trace");
                assert_eq!(trace.len(), 3, "{spec} {backend}: {v}");
                assert_eq!(
                    format!("x = {}", trace[2]["tla"]["x"].as_str().expect("x")),
                    last,
                    "{spec} {backend}: {v}"
                );
            }
        }
    }

    /// TLCExt's AssertEq is TLA+ that TLC evaluates, so a failing one prints its values once,
    /// not again as the trace is rebuilt, and its PrintT is located at the spec's AssertEq
    #[test]
    fn a_failing_assert_eq_prints_as_tlcs_does() {
        let failure = ["\"Assertion failed\"", "<<2>>", "<<0>>"];
        let (out, v) = auto("RuntimeAssertEq", &[]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert_eq!(
            steps(&v),
            [("Initial predicate", 0), ("Next", 1), ("Next", 2)],
            "{v}"
        );
        assert_eq!(prints(&v), failure, "{v}");
        declines("RuntimeAssertEq", &[], Decline::Effect);

        // TLC's -continue checks on, and the summary keeps what each failure printed
        let (out, v) = auto("RuntimeAssertEq", &["--continue"]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(
            prints(&v),
            [&failure[..], &["\"Assertion failed\"", "<<3>>", "<<1>>"]].concat(),
            "{v}"
        );

        // a simulated failure's trace names its steps without printing again
        let (out, v) = auto("RuntimeAssertEq", &["--simulate", "--threads", "1"]);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(prints(&v), failure, "{v}");
    }

    /// The PrintT inside TLCExt's AssertEq keeps a model off the GPU, placed at the spec's own
    /// AssertEq call rather than in the library
    #[test]
    fn a_printing_library_operator_is_placed_at_the_specs_call() {
        let dir = tempfile::tempdir().expect("temp dir");
        let (tla, cfg) = (
            dir.path().join("AssertInts.tla"),
            dir.path().join("AssertInts.cfg"),
        );
        // integers rather than RuntimeAssertEq's tuples, whose text alone already keeps every
        // compiled backend from the model
        std::fs::write(
            &tla,
            "---- MODULE AssertInts ----\nEXTENDS Naturals, TLCExt\nVARIABLE x\nInit == x = 0\n\
             Next == x < 3 /\\ x' = x + 1\nInv == AssertEq(x, x % 2)\n====\n",
        )
        .expect("write the spec");
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write the cfg");
        let v = gpu_report(
            tla.to_str().expect("utf-8 path"),
            cfg.to_str().expect("utf-8 path"),
        );
        assert_eq!(v["eligible"], false, "{v}");
        let b = &v["blockers"][0];
        assert_eq!(b["kind"], "cpu_only_builtin", "{v}");
        assert_eq!(b["subject"]["name"], "PrintT", "{v}");
        assert_eq!(
            (&b["location"]["line"], &b["location"]["column"]),
            (&6.into(), &8.into()),
            "{v}"
        );
        assert!(
            b["location"]["file"]
                .as_str()
                .is_some_and(|f| f.ends_with("AssertInts.tla")),
            "{v}"
        );
        assert!(
            b["reason"]
                .as_str()
                .is_some_and(|r| r.starts_with("`PrintT` is a CPU-only runtime builtin")),
            "{v}"
        );
    }

    /// TLC's counters depend on the order it explores states in. The interpreter searches in
    /// that order and answers as TLC does, and a compiled search asked for by name declines
    #[test]
    fn tlcs_counters_read_in_tlcs_order() {
        let (out, v) = auto("RuntimeCounter", &[]);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), (4, 4, 4), "{v}");

        declines("RuntimeCounter", &[], Decline::Effect);
    }

    /// Models with runtime operators run --dump-dot and --coverage in TLC's order on one worker,
    /// liveness checks included, whose Next prints once for each state it expands and again as
    /// TLC's liveness pass evaluates it
    #[test]
    fn dump_dot_and_coverage_run_the_runtime_operators_in_order() {
        let want_prints = runtime_print_tlc();
        let dir = tempfile::tempdir().expect("temp dir");
        for backend in ORDERED {
            let dot = dir.path().join(format!("runtime-print-{backend}.dot"));
            let (out, v) = check(
                "RuntimePrint",
                &[
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--coverage",
                    "--dump-dot",
                    dot.to_str().expect("utf-8 path"),
                ],
            );
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
            assert_eq!(prints(&v), want_prints, "{backend}: {v}");
            let cov = v["coverage"].as_array().expect("coverage");
            assert_eq!(cov.len(), 2, "{backend}: {v}");
            assert_eq!(cov[0]["action"], "Init", "{backend}: {v}");
            assert_eq!(cov[0]["generated"], 1, "{backend}: {v}");
            assert_eq!(cov[0]["distinct"], 1, "{backend}: {v}");
            assert_eq!(cov[1]["action"], "Next", "{backend}: {v}");
            assert_eq!(cov[1]["generated"], 2, "{backend}: {v}");
            assert_eq!(cov[1]["distinct"], 2, "{backend}: {v}");
            let dot_text = std::fs::read_to_string(&dot).expect("dot output");
            assert!(dot_text.contains("digraph"), "{backend}: {dot_text}");
        }
        declines("RuntimePrint", &["--coverage"], Decline::Effect);

        let tla = dir.path().join("RuntimePrintLive.tla");
        let cfg = dir.path().join("RuntimePrintLive.cfg");
        std::fs::write(
            &tla,
            "---- MODULE RuntimePrintLive ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == PrintT(x) /\\ x' = 1 - x\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             Live == <>(x = 1)\n\
             ====\n",
        )
        .expect("write tla");
        std::fs::write(&cfg, "SPECIFICATION Spec\nPROPERTY Live\n").expect("write cfg");
        let tla_s = tla.to_str().expect("utf-8 path");
        let cfg_s = cfg.to_str().expect("utf-8 path");
        for backend in ORDERED {
            let out = run(&[
                "check",
                tla_s,
                cfg_s,
                "--cpu",
                "--cpu-backend",
                backend,
                "--coverage",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
            assert_eq!(
                prints(&v),
                ["0", "0", "0", "0", "1", "1", "1", "1"],
                "{backend}: {v}"
            );
        }
        assert_compiled_declines(&[tla_s, cfg_s, "--coverage"], Decline::Effect, &[]);
    }

    /// The prints come before the summary in the human report, one line each
    #[test]
    fn the_human_report_prints_what_tlc_prints() {
        let out = run(&["check", "specs/regress/RuntimeRegisters.tla", "--cpu"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}");
        let at = text.find("<<0, 10>>\n<<1, 11>>\n<<2, 13>>\n").expect(&text);
        assert!(at < text.find("4 states generated").expect(&text), "{text}");
    }

    #[cfg(all(target_os = "macos", feature = "metal"))]
    #[test]
    fn gpu_refuses_by_name_and_auto_checks_on_the_cpu() {
        // the refusal comes before any device is looked for, unless this is set
        let check = |extra: &[&str]| {
            let args = ["check", "specs/regress/RuntimePrint.tla"];
            warpspec(&[&args[..], extra].concat())
                .env_remove("WARPSPEC_NO_GPU")
                .output()
                .expect("run warpspec")
        };
        let human = check(&["--gpu"]);
        let err = format!(
            "{}{}",
            String::from_utf8_lossy(&human.stderr),
            stdout(&human)
        );
        assert_eq!(human.status.code(), Some(1), "{err}");
        for want in [
            "`PrintT` is a CPU-only runtime builtin: it prints as states are explored",
            "(RuntimePrint.tla:7:12)",
            "`Print` is a CPU-only runtime builtin",
            "(RuntimePrint.tla:10:12)",
            "run with --cpu",
        ] {
            assert!(err.contains(want), "{want}: {err}");
        }

        // a check and the report name each builtin and where the spec calls it
        let named = |v: &Value, blockers: &Value| {
            let placed: Vec<_> = blockers
                .as_array()
                .expect("blockers")
                .iter()
                .map(|b| {
                    assert_eq!(b["kind"], "cpu_only_builtin", "{v}");
                    (
                        b["subject"]["name"].as_str().expect("name").to_owned(),
                        b["location"]["line"].as_u64().expect("line"),
                        b["location"]["column"].as_u64().expect("column"),
                    )
                })
                .collect();
            let calls = [("PrintT".into(), 7, 12), ("Print".into(), 10, 12)];
            assert_eq!(placed, calls, "{v}");
        };
        for walks in [&[][..], &["--simulate"]] {
            let out = check(&[&["--gpu", "--json"], walks].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{v}");
            assert_eq!(v["error"]["kind"], "generation", "{v}");
            assert_eq!(
                v["error"]["hint"], "remove the PrintT calls, or run with --cpu",
                "{v}"
            );
            assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
            named(&v, &v["gpu_ineligible"]["blockers"]);
        }
        let spec = "specs/regress/RuntimePrint";
        let v = gpu_report(&format!("{spec}.tla"), &format!("{spec}.cfg"));
        named(&v, &v["blockers"]);

        // without --gpu or --cpu the check goes to the CPU and prints as TLC does
        let out = check(&["--threads", "1", "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["backend"], "cpu", "{v}");
        assert_eq!(v["gpu_ineligible"]["outcome"], "cpu_fallback", "{v}");
        named(&v, &v["gpu_ineligible"]["blockers"]);
        assert_eq!(prints(&v), runtime_print_tlc(), "{v}");
    }
}

/// `--dump-dot` and `--coverage` under every CPU backend: the zero-rustc backend runs the
/// labeled search through the model ABI, so each writes the dump and counts rustc does and
/// reaches the plain search's verdict, with deadlock checked and under `--no-deadlock`, or
/// TLC's where the plain search ranks a level's failures and stops on one TLC never meets,
/// and each places a successor that fails to evaluate where `successors` met it and labels
/// each copy of a successor with the action that built it
#[test]
fn dump_dot_and_coverage_agree_across_cpu_backends() {
    let cases: [(&str, &[&str], &str, i32); 8] = [
        ("tests/specs/Coverage.tla", &[], "ok", 0),
        // each backend's labeled successors give each copy the action that built it
        ("tests/specs/MultiLabel.tla", &[], "ok", 0),
        // a state whose successors the CONSTRAINT all pruned is ranked
        ("tests/specs/OnlyPruned.tla", &[], "ok", 0),
        // Big's step fails Small before Div divides by zero, matching TLC (exit 12)
        ("tests/specs/DivStep.tla", &[], "violation", 12),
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
        let mut seen = Vec::new();
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let mut args = vec!["check", spec, "--cpu", "--cpu-backend", backend, "--json"];
            args.extend_from_slice(flags);
            let plain = json(&run(&args));
            assert_eq!(
                plain["result"], result,
                "{spec} {flags:?} {backend}: {plain}"
            );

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
            if plain["exit_code"] == code {
                assert_eq!(verdict(&v), verdict(&plain), "{at}");
            } else {
                assert_eq!(v["violation"]["property"], "Small", "{at}: {v}");
                assert_eq!(v["trace"][1]["vars"]["x"], 2, "{at}: {v}");
            }
            let text = std::fs::read_to_string(&dot).expect("the dump");
            seen.push((backend, text, coverage_rows(&v)));
        }
        let (_, dot, rows) = seen.last().expect("two backends");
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

/// `--dump-dot` and `--coverage` make the checks TLC makes on the states a CONSTRAINT prunes,
/// as the plain search does: an initial state (`PrunedStartInv`) and a successor
/// (`ConstraintOrder`) that fail an invariant TLC reports are reported
#[test]
fn dump_dot_and_coverage_check_pruned_states() {
    let dir = tempfile::tempdir().expect("temp dir");
    let dot = dir.path().join("pruned.dot");
    for (spec, cfg, inv, states) in [
        (
            "specs/regress/PrunedStart",
            "specs/regress/PrunedStartInv",
            "Low",
            1,
        ),
        (
            "tests/specs/ConstraintOrder",
            "tests/specs/ConstraintOrder",
            "Inv",
            2,
        ),
    ] {
        for backend in harness::active_backends(&["jit", "rustc"]) {
            let out = run(&[
                "check",
                &format!("{spec}.tla"),
                &format!("{cfg}.cfg"),
                "--cpu-backend",
                backend,
                "--coverage",
                "--dump-dot",
                dot.to_str().expect("utf-8 path"),
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{cfg} {backend}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{cfg} {backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(states),
                "{cfg} {backend}: {v}"
            );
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
        let spec = format!("tests/specs/{name}.tla");
        let tlc = parse_dot(
            &std::fs::read_to_string(
                repo().join(format!("results/tlc/dump/{}.dot", name.to_lowercase())),
            )
            .expect("TLC's dump"),
        );
        let mut seen = Vec::new();
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let plain = json(&run(&[
                "check",
                &spec,
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]));
            assert_eq!(plain["result"], "error", "{name} {backend}: {plain}");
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
            // each divides by zero, the Integers module's error, which TLC exits 255 on
            assert_eq!(out.status.code(), Some(255), "{at}: {v}");
            assert_eq!(verdict(&v), verdict(&plain), "{at}");
            assert_eq!(v["coverage_constraint_pruned"], 0, "{at}: {v}");
            let g = parse_dot(&std::fs::read_to_string(&dot).expect("the dump"));
            assert_eq!(g, tlc, "{at}");
            seen.push((backend, coverage_rows(&v)));
        }
        let (_, rows) = seen.last().expect("two backends");
        for (backend, r) in &seen {
            assert_eq!(r, rows, "{name}: {backend}'s coverage differs from rustc's");
        }
    }
}

#[test]
fn writes_tlcs_state_dump_and_counterexample_files() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let (json_path, tla_path, dump) = (
        work.path().join("trace.json"),
        work.path().join("trace.tla"),
        work.path().join("states.dump"),
    );
    let path = |p: &Path| p.to_str().expect("a UTF-8 path").to_string();
    let out = run(&[
        "check",
        "tests/specs/tlc/Dumps.tla",
        "tests/specs/tlc/DumpsInvariant.cfg",
        "--cpu",
        "--diff-trace",
        "--dump-trace-json",
        &path(&json_path),
        "--dump-trace-tla",
        &path(&tla_path),
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    // --diff-trace prints only what each step changes, but the last state whole
    assert!(
        text.contains(
            "State 2: <Step>\n/\\ a = 1\n/\\ s = {0}\n/\\ w = <<0>>\n\nState 3: <Step>\n/\\ a = 2\n/\\ r = [k |-> \"p\"]\n"
        ),
        "{text}"
    );
    assert!(
        text.contains(&format!(
            "Wrote the counterexample to {}.",
            json_path.display()
        )),
        "{text}"
    );
    let written: Value =
        serde_json::from_str(&std::fs::read_to_string(&json_path).expect("the json trace"))
            .expect("json");
    assert_eq!(written["vars"], serde_json::json!(["a", "r", "s", "w"]));
    assert_eq!(
        written["counterexample"]["state"][2],
        serde_json::json!([3, {"a": 2, "r": {"k": "p"}, "s": [0, 1], "w": [0, 1]}])
    );
    let tla = std::fs::read_to_string(&tla_path).expect("the tla trace");
    // named after the file, so it parses as a module wherever it is written
    assert!(tla.starts_with("---- MODULE trace ----\n"), "{tla}");
    assert!(
        tla.ends_with(
            "<<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>}]\n\n===="
        ),
        "{tla}"
    );

    let states = run(&[
        "check",
        "tests/specs/tlc/Dumps.tla",
        "tests/specs/tlc/Dumps.cfg",
        "--cpu",
        "--json",
        "--dump-states",
        &path(&dump),
    ]);
    let v = json(&states);
    assert_eq!(states.status.code(), Some(0), "{v}");
    assert_eq!(v["dump_states"]["states"], 6, "{v}");
    let text = std::fs::read_to_string(&dump).expect("the state dump");
    assert!(
        text.starts_with(
            "State 1:\n/\\ a = 0\n/\\ r = [k |-> \"p\"]\n/\\ s = {}\n/\\ w = <<>>\n\nState 2:\n"
        ) && text.ends_with(
            "State 6:\n/\\ a = 2\n/\\ r = [k |-> \"q\"]\n/\\ s = {0, 1}\n/\\ w = <<7, 0, 1>>\n\n"
        ),
        "{text}"
    );
}

/// The cfg's POSTCONDITIONs, evaluated once the check is done over its counts, as TLC
/// 2026.12.01 does: the messages and exit codes below are TLC's
#[test]
fn postconditions_read_the_finished_run() {
    let post = |cfg: &str, extra: &[&str]| {
        let cfg = format!("tests/specs/tlc/{cfg}.cfg");
        let args = [
            &["check", "tests/specs/tlc/Post.tla", &cfg, "--cpu"][..],
            extra,
        ]
        .concat();
        run(&args)
    };

    // TLCGet's counters, the stats record, the level and an empty CounterExample
    let out = post("Post", &["--json"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["postcondition"]["checked"][0]["name"], "Counted", "{v}");
    assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{v}");

    // the first that is FALSE is TLC's error, after those that hold
    let out = post("PostFalse", &["--json"]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["kind"], "postcondition", "{v}");
    assert_eq!(v["violation"]["property"], "Miscounted", "{v}");
    assert_eq!(v["stats"]["distinct"], 4, "{v}");
    let checked = v["postcondition"]["checked"].as_array().expect("checked");
    assert_eq!(checked.last().expect("one")["name"], "Miscounted", "{v}");
    assert_eq!(checked.last().expect("one")["outcome"], "false", "{v}");
    let text = stdout(&post("PostFalse", &[]));
    assert!(
        text.contains(
            "Postcondition Miscounted at line 17, col 15 to line 17, col 36 of module Post is false.\n4 states generated, 4 distinct states found, 0 states left on queue."
        ),
        "{text}"
    );
    assert!(!text.contains("No error has been found"), "{text}");

    let out = post("PostFailed", &[]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    assert!(
        stdout(&out).contains(
            "Evaluating postcondition Undefined at line 18, col 14 to line 18, col 56 of module Post failed."
        ),
        "{}",
        stdout(&out)
    );

    // after a violation, CounterExample is its trace and the violation's exit code stands
    let out = post("PostViolated", &["--json"]);
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    let v = json(&out);
    assert_eq!(
        v["postcondition"]["printed"],
        serde_json::json!(["<<[x |-> 0], [x |-> 1], [x |-> 2]>>", "2", "{\"Next\"}"]),
        "{v}"
    );

    // TLC's simulator counts no distinct states
    let out = post("Post", &["--simulate", "--seed", "1"]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("TLCGet(distinct) was undefined."),
        "{}",
        stdout(&out)
    );
}

/// EWD998ChanTrace's trace validation: a POSTCONDITION accepts the log when the search's
/// diameter reaches its end, and prints the first entry no behavior explains otherwise
#[test]
fn trace_validation_reads_the_diameter() {
    let check = |cfg: &str| {
        run(&[
            "check",
            "tests/specs/TraceLog.tla",
            &format!("tests/specs/TraceLog{cfg}.cfg"),
            "--cpu",
        ])
    };
    let out = check("Matched");
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let out = check("Unmatched");
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    assert!(
        stdout(&out).contains(
            "<<\"Failed matching the trace to (a prefix of) a behavior:\", 7>>  FALSE\nPostcondition TraceAccepted at line 19, col 5 to line 21, col 91 of module TraceLog is false."
        ),
        "{}",
        stdout(&out)
    );
}

/// What a POSTCONDITION reads of the run beyond its counts, each as TLC 2026.12.01 prints it
/// for the same command line
#[test]
fn postconditions_read_the_run_s_settings_and_counterexample() {
    let printed = |spec: &str, cfg: &str, extra: &[&str]| {
        let spec = format!("tests/specs/tlc/{spec}.tla");
        let cfg = format!("tests/specs/tlc/{cfg}.cfg");
        let args = [&["check", &spec, &cfg, "--cpu", "--json"][..], extra].concat();
        let out = run(&args);
        let v = json(&out);
        (out.status.code(), v["postcondition"]["printed"].clone(), v)
    };

    // TLCGet("config") is the run's: -simulate num=4 -depth 7 -seed 42 on one worker
    let sim = [
        "--simulate",
        "--traces",
        "4",
        "--depth",
        "7",
        "--seed",
        "42",
        "--threads",
        "1",
    ];
    let (code, p, v) = printed("Post", "PostSimFields", &sim);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(
        p[0], "<<\"simulate\", 4, 7, \"0\", \"random\", \"42\", 1, FALSE>>",
        "{v}"
    );
    // the whole record holds where TLC is installed, which warpspec does not know, and a
    // search's holds the seed and the fingerprint polynomial, which TLC picks at random
    // without -seed and -fp, so both are refused, while their other fields read
    let installed = "TLCGet(\"config\").install: TLC reports the directory its own installation \
                     runs from, which warpspec does not know";
    let seeded = "TLCGet(\"config\").seed: TLC picks its seed at random unless the command line \
                  gives one, so the value it reports is not known; give warpspec tlc -seed N";
    for (extra, why) in [(&sim[..], installed), (&["--threads", "2"], seeded)] {
        let (code, _, v) = printed("Post", "PostConfig", extra);
        assert_eq!(code, Some(1), "{extra:?}: {v}");
        assert_eq!(v["result"], "stopped", "{extra:?}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{extra:?}: {v}");
        assert_eq!(
            v["error"]["message"],
            format!("POSTCONDITION Config: {why}"),
            "{extra:?}: {v}"
        );
        assert_eq!(
            v["error"]["hint"],
            "the search itself found no error; remove the POSTCONDITION or _POSSIBLE entry from \
             the cfg to check the model without it",
            "{extra:?}: {v}"
        );
        assert_eq!(
            v["postcondition"]["checked"][0]["outcome"], "refused",
            "{extra:?}: {v}"
        );
        assert!(v["stats"].is_null(), "{extra:?}: {v}");
    }
    let (code, p, v) = printed("Post", "PostConfigFields", &["--threads", "2"]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(p[0], "<<\"bfs\", 2, FALSE>>", "{v}");

    // --continue runs to its end, so its counts are TLC's, with no counterexample
    let (_, p, v) = printed("Post", "PostContinue", &["--continue"]);
    assert_eq!(p, serde_json::json!(["<<4, 4, 4, 0>>"]), "{v}");

    // --no-trace keeps the trace out of the report, not from the POSTCONDITION
    let (code, p, v) = printed("Post", "PostViolated", &["--no-trace"]);
    assert_eq!(code, Some(12), "{v}");
    assert!(v["trace"].is_null(), "{v}");
    assert_eq!(p[0], "<<[x |-> 0], [x |-> 1], [x |-> 2]>>", "{v}");

    // a lasso's CounterExample has the step closing its cycle, back to a state or stuttering,
    // pretty-printed across lines as TLC's PrintT prints it
    let sim = ["--simulate", "--traces", "2", "--depth", "6", "--seed", "1"];
    let (code, p, v) = printed("PostLasso", "PostLasso", &sim);
    assert_eq!(code, Some(13), "{v}");
    assert_eq!(
        p,
        serde_json::json!([
            "[ state |-> {<<1, [x |-> 0]>>, <<2, [x |-> 1]>>},",
            "  action |->",
            "      { << <<1, [x |-> 0]>>,",
            "           [ name |-> \"Next\",",
            "             location |->",
            "                 [ beginLine |-> 8,",
            "                   beginColumn |-> 9,",
            "                   endLine |-> 8,",
            "                   endColumn |-> 18,",
            "                   module |-> \"PostLasso\" ] ],",
            "           <<2, [x |-> 1]>> >>,",
            "        << <<2, [x |-> 1]>>,",
            "           [ name |-> \"Next\",",
            "             location |->",
            "                 [ beginLine |-> 8,",
            "                   beginColumn |-> 9,",
            "                   endLine |-> 8,",
            "                   endColumn |-> 18,",
            "                   module |-> \"PostLasso\" ] ],",
            "           <<1, [x |-> 0]>> >> } ]",
            "<<[x |-> 0], [x |-> 1]>>",
        ]),
        "{v}"
    );
    let (code, p, v) = printed("PostLasso", "PostLassoUnfair", &sim);
    assert_eq!(code, Some(13), "{v}");
    assert_eq!(
        p,
        serde_json::json!([
            "[ state |-> {<<1, [x |-> 0]>>},",
            "  action |->",
            "      { << <<1, [x |-> 0]>>,",
            "           [ name |-> \"UnnamedAction\",",
            "             location |->",
            "                 [ beginLine |-> 0,",
            "                   beginColumn |-> 0,",
            "                   endLine |-> 0,",
            "                   endColumn |-> 0,",
            "                   module |-> \"--TLA+ BUILTINS--\" ] ],",
            "           <<1, [x |-> 0]>> >> } ]",
            "<<[x |-> 0]>>",
        ]),
        "{v}"
    );
}

/// A variable that is NULL or one of many records, typed as a variant record, compared with
/// functions, constant or runtime tuples and packed sequences from either side and sets of
/// functions, joined with other model values and field sets, chosen by IF against model
/// values and tuples, given to DOMAIN, an EXCEPT with a runtime key and the arena, stored in
/// a function variable, or holding records of another field; records whose field is an
/// integer or a boolean by turns; an EXCEPT on a value that is a tuple or a record, or
/// records of other fields, by turns, whose index writes a register, whose key is no string,
/// a runtime record, one holding a sequence, or clashes inside a tuple with the domain's, or
/// whose replacement or path fails on a member never held there or at a key it lacks; an
/// EXCEPT on a sequence at an untyped model value or whose replacement fails only outside
/// it; and folds over a runtime set that write TLC's registers, skip their recursive call,
/// never reach their base, compare values of different kinds, at the top or inside records
/// and only where reached, or call an operator the config replaces, each against TLC
/// 2026.11.28's verdict and counts
#[test]
fn variant_records_and_set_folds_match_tlc() {
    let check = |spec: &str| {
        let out = run(&[
            "check",
            &format!("specs/regress/{spec}.tla"),
            &format!("specs/regress/{spec}.cfg"),
            "--cpu",
            "--json",
        ]);
        json(&out)
    };
    for (spec, want) in [
        ("VarNullFunEq", (132, 8582, 2)),
        ("VarModelJoin", (268, 17960, 2)),
        ("VarModelSelect", (264, 17164, 2)),
        ("EnumExceptKinds", (3, 7, 2)),
        ("FoldSkippedCall", (3, 6, 1)),
        ("FoldBaseUnreached", (4, 8, 1)),
        ("VarTupleEq", (66, 4291, 2)),
        ("VarFunctionSet", (66, 4291, 2)),
        ("VarMixedField", (67, 4423, 2)),
        ("VarSelectProduct", (132, 8582, 2)),
        ("VarExceptDynamicKey", (132, 8714, 2)),
        ("VarRecExceptKey", (132, 8582, 2)),
        ("VarInternEq", (132, 198, 2)),
        ("EnumExceptDomain", (3, 7, 2)),
        ("FoldOverrideLazy", (2, 4, 1)),
        ("VarRecordTuple", (66, 4291, 2)),
        ("VarInternDomain", (132, 198, 2)),
        ("ExceptGuardedReplacement", (3, 7, 2)),
        ("ExceptNestedFailed", (3, 7, 2)),
        ("ExceptAbsentReplacement", (3, 7, 2)),
        ("FoldMixedNestedUnreached", (1, 2, 1)),
        ("FoldDisjointNested", (2, 3, 2)),
        ("VarRuntimeTuple", (132, 8582, 2)),
        ("VarRuntimeTupleEq", (132, 8582, 2)),
        ("VarTransferShape", (4289, 8514, 2)),
        ("RecordKeyExcept", (2, 4, 1)),
        ("SeqAbsentReplacement", (2, 3, 2)),
        ("VarPackedTuple", (66, 4291, 2)),
        ("VarPackedTupleRight", (66, 4291, 2)),
        ("RecordPackedSequenceKey", (2, 3, 2)),
    ] {
        let v = check(spec);
        assert_eq!(v["result"], "ok", "{spec}: {v}");
        assert_eq!(counts(&v), want, "{spec}: {v}");
    }
    // TLC runs the outermost step first, so its register holds the first member last
    let v = check("FoldRegisterOrder");
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    // a NULL stored in a function variable, an EXCEPT whose index adds to a register once,
    // and a fold calling an operator the config replaces with one writing a register
    for spec in [
        "VarMapCoerce",
        "EnumExceptIndexEffect",
        "FoldOverrideEffects",
    ] {
        let v = check(spec);
        assert_eq!(v["result"], "violation", "{spec}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{spec}: {v}");
    }
    // DOMAIN of NULL, comparing `TRUE` or a record of `TRUE` with `{}` in a fold, an EXCEPT
    // on a record at an integer key, at a tuple key holding a Boolean where the domain's
    // holds an integer, or whose every replacement fails, a record compared with a tuple
    // on its right, and a sequence of one element compared with a record or a record with
    // a sequence are TLC's errors
    for spec in [
        "VarNullDomain",
        "FoldMixedSet",
        "FoldMixedNested",
        "ExceptMixedKey",
        "ExceptNestedKeyClash",
        "ExceptNullableNestedKey",
        "ExceptOnlyBadReplacement",
        "VarRuntimeTupleRight",
        "VarRuntimeTupleEqRight",
        "VarPackedTupleStop",
        "VarPackedTupleLeftStop",
    ] {
        let v = check(spec);
        assert_eq!(v["result"], "error", "{spec}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{spec}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{spec}: {v}");
    }
    // a model value as a sequence's EXCEPT key is TLC's error on a tuple but leaves
    // `[i \in {1} |-> 0]` as it is, which a packed sequence does not tell apart: a variable
    // every function the spec stores into is built alike follows that build, as TLC does
    let v = check("SeqFunctionModelKey");
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(counts(&v), (2, 3, 2), "{v}");
    // a tuple stored through an operator's parameter, an INSTANCE's substitution or another
    // variable is what the EXCEPT updates, where TLC stops (exit 76) on the first successor
    for spec in [
        "ParamStoreModelKey",
        "InstStoreModelKey",
        "VarCycleModelKey",
    ] {
        let v = check(spec);
        assert_eq!(v["result"], "error", "{spec}: {v}");
        assert_eq!(v["exit_code"], 76, "{spec}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{spec}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{spec}: {v}");
        assert_eq!(counts(&v), (2, 2, 2), "{spec}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(2), "{spec}: {v}");
    }
}

/// TLC fails the EXCEPT on the first of two initial states, which its second pass over Init built
/// as a tuple, and counts both (exit 75)
#[test]
fn a_model_value_key_on_an_initial_tuple_is_tlcs_error() {
    for backend in ["auto", "cranelift"] {
        let out = run(&[
            "check",
            "specs/regress/RuntimeTupleModelKey.tla",
            "specs/regress/RuntimeTupleModelKey.cfg",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["result"], "error", "{backend}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(1),
            "{backend}: {v}"
        );
        assert_eq!(v["trace"][0]["tla"]["k"], "A", "{backend}: {v}");
        assert_eq!(v["trace"][0]["tla"]["s"], "<<0>>", "{backend}: {v}");
    }
}

/// IOUtils, CSV, Randomization, TLCExt, SVG, Statistics and CBOR at startup, in a directory of their
/// own: every value the fixtures assume is TLC's, records print in TLC's field order (the
/// order names first appear), and the files they leave are the bytes TLC writes, which a
/// process run at startup already sees
#[test]
fn community_io_and_visualization_match_tlc() {
    for spec in [
        "CommunityIO",
        "CommunityViz",
        "CommunityCBOR",
        "CommunityIOEdges",
    ] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        if spec == "CommunityIOEdges" {
            std::fs::create_dir(dir.path().join("adir")).expect("make adir");
            std::fs::write(dir.path().join("bad.txt"), b"a\xff").expect("write bad.txt");
            std::fs::write(dir.path().join("over.txt"), b"ab\xffcd").expect("write over.txt");
        }
        for ext in ["tla", "cfg"] {
            std::fs::copy(
                repo().join(format!("tests/specs/{spec}.{ext}")),
                dir.path().join(format!("{spec}.{ext}")),
            )
            .expect("copy the fixture");
        }
        let out = warpspec(&["check", &format!("{spec}.tla"), "--cpu"])
            .current_dir(dir.path())
            .output()
            .expect("run warpspec");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{spec}: {text}");
        assert!(
            text.contains("2 states generated, 1 distinct states found, 0 states left on queue."),
            "{spec}: {text}"
        );
        let read = |f: &str| std::fs::read_to_string(dir.path().join(f)).expect("a written file");
        if spec == "CommunityIO" {
            assert_eq!(read("out.csv"), "1#\"x\"\nb#a\n{1, 2}#7\n");
            assert_eq!(read("note.txt"), "hello\nmore");
            assert!(
                text.contains(
                    "<<[b |-> \"\\\"x\\\"\", a |-> \"1\"], [b |-> \"a\", a |-> \"b\"], [b |-> \"7\", a |-> \"{1, 2}\"]>>"
                ),
                "{text}"
            );
        } else if spec == "CommunityIOEdges" {
            // the row written after the process emptied the file, and the bytes Serialize
            // left in place, are TLC's
            assert_eq!(read("rows.csv"), "2\n");
            assert_eq!(
                std::fs::read(dir.path().join("bad.txt")).expect("bad.txt"),
                b"xy"
            );
            assert_eq!(
                std::fs::read(dir.path().join("over.txt")).expect("over.txt"),
                b"XY\xffcd"
            );
        } else if spec == "CommunityCBOR" {
            let bytes = std::fs::read(dir.path().join("out.cbor")).expect("out.cbor");
            assert_eq!(
                bytes,
                [
                    163, 97, 97, 131, 1, 98, 195, 169, 217, 1, 2, 130, 216, 39, 97, 109, 216, 39,
                    97, 110, 97, 98, 217, 128, 232, 130, 130, 2, 245, 130, 5, 217, 1, 2, 128, 97,
                    99, 57, 1, 43
                ]
            );
        } else {
            let svg = "<svg style='x' xmlns:xlink='http://www.w3.org/1999/xlink' xmlns='http://www.w3.org/2000/svg' viewBox='0 0 100 50'><g id='g'><circle fill='red' stroke-width='2' cx='10' cy='20' r='3'></circle><text x='5' y='6'>&lt;&lt;a&gt;&gt;</text></g></svg>";
            assert_eq!(read("frame_007.svg"), svg);
            assert!(text.contains(&format!("{svg:?}")), "{text}");
        }
    }

    // SetToSeq of strings a state holds lists them in TLC's order, not by their text
    let out = run(&[
        "check",
        "specs/regress/SetToSeqStrings.tla",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (8, 13, 4), "{v}");

    // a process run for each state is a side effect TLC repeats per state, which the
    // generator refuses rather than run once
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(
        dir.path().join("R.tla"),
        "---- MODULE R ----\nEXTENDS Naturals, TLC, IOUtils\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == IOExec(<<\"echo\", ToString(x)>>).exitValue = 0\n====\n",
    )
    .expect("write R.tla");
    std::fs::write(
        dir.path().join("R.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .expect("write R.cfg");
    let out = warpspec(&["check", "R.tla", "--cpu"])
        .current_dir(dir.path())
        .output()
        .expect("run warpspec");
    let text = stdout(&out) + &String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains(
            "IOUtils!IOExec runs echo 0, which cannot run for each state outside ordered evaluation"
        ),
        "{text}"
    );

    // TLC compares Any with nothing, itself included, which fails the ASSUME (exit 10)
    let out = run(&["check", "specs/regress/AnyEq.tla", "--cpu"]);
    assert_eq!(out.status.code(), Some(10), "{}", stdout(&out));
    assert!(
        stdout(&out).contains("Attempted to compare ANY with the value"),
        "{}",
        stdout(&out)
    );
}

/// Each fixture in `specs/review` exits as TLC 1.8.0 with CommunityModules does: 0 when its
/// ASSUMEs or invariant hold, 10 when an ASSUME fails
#[test]
fn review_fixtures_exit_as_tlc_does() {
    let mut wrong = Vec::new();
    for (spec, code) in [
        // Any prints as "ANY"
        ("AnyPrints", 10),
        // CBOR nested 512 deep decodes, as in TLC
        ("CborDeep", 0),
        // a CBOR set compares its records by TLC's field order, which here meets an int
        // against a string in one and two ints in the other
        ("CborSetUnordered", 10),
        ("CborSetOrdered", 0),
        // with all observed counts 0 the p-value is NaN, which ChiSquare does not reject
        ("ChiSquareZero", 10),
        // records Java builds print in its order, records the spec writes in TLC's
        ("ExecShapeBuilt", 0),
        ("ExecShapeLiteral", 10),
        ("CounterExampleLiteral", 10),
        // SetToSeq compares ints with strings, which TLC refuses, and lists strings in the
        // order TLC interns them
        ("SetToSeqMixed", 10),
        ("SetToSeqInterned", 0),
        ("SetToSeqSparse", 0),
        // two computed attribute names
        ("SvgComputedNames", 0),
        // malformed UTF-8 lengths and a read-only file, which the test makes
        ("TextErrors", 0),
        // Any, registers, CSVRead, ChiSquare's significance, functions where the Java takes
        // a tuple or record, and CBOR's strings, keys and model values
        ("JavaParity", 0),
        // reads and writes in definitions nothing uses, which TLC computes at startup
        ("StartupEffects", 0),
        // CREATE_NEW on a link that leads nowhere, and a file this user may only write
        ("TextLinks", 0),
    ] {
        let dir = tempfile::tempdir().expect("a temporary directory");
        if spec == "StartupEffects" {
            std::fs::write(dir.path().join("t.txt"), "old").expect("write t.txt");
            std::fs::write(dir.path().join("r.csv"), "y\n").expect("write r.csv");
            std::fs::write(dir.path().join("c.cbor"), [1]).expect("write c.cbor");
        }
        // the dangling link and the write-only file need Unix links and modes
        if spec == "TextLinks" && !plant_text_links(dir.path()) {
            continue;
        }
        if spec == "TextErrors" {
            for (f, b) in [
                ("f1", &b"a\xe2A"[..]),
                ("f2", b"a\xf0\x9f\x98Az"),
                ("f3", b"a\xf0\x9f"),
                ("f4", b"a\xf5A"),
                ("f5", b"a\xc3A"),
                ("f6", b"a\xed\xa0\x80z"),
                ("f7", b"a\xe0\x80\x80z"),
                ("f8", b"a\xf0\x9fA"),
                ("f9", b"a\xe0\x80"),
                ("f10", b"a\xf4\x90\x80\x80z"),
                ("f11", b"a\xc0\x80"),
                ("f12", b"a\xf0\x80"),
                ("trunc", b"a\xe2\x82"),
                ("mid", b"ab\xe2\x82cd"),
            ] {
                std::fs::write(dir.path().join(format!("{f}.txt")), b).expect("write a file");
            }
            let ro = dir.path().join("ro.txt");
            std::fs::write(&ro, "old").expect("write ro.txt");
            let mut perm = std::fs::metadata(&ro).expect("ro.txt").permissions();
            perm.set_readonly(true);
            std::fs::set_permissions(&ro, perm).expect("make ro.txt read-only");
            // root writes a read-only file, so TLC too would write it there
            if std::fs::OpenOptions::new().write(true).open(&ro).is_ok() {
                continue;
            }
        }
        for ext in ["tla", "cfg"] {
            std::fs::copy(
                repo().join(format!("tests/specs/review/{spec}.{ext}")),
                dir.path().join(format!("{spec}.{ext}")),
            )
            .expect("copy the fixture");
        }
        let out = warpspec(&["check", &format!("{spec}.tla"), "--cpu"])
            .current_dir(dir.path())
            .output()
            .expect("run warpspec");
        if out.status.code() != Some(code) {
            let exit = out.status.code();
            wrong.push(format!("{spec}: {exit:?}, want {code}: {}", stdout(&out)));
        }
        if spec == "TextErrors" {
            assert_eq!(
                std::fs::read_to_string(dir.path().join("ro.txt")).expect("ro.txt"),
                "old"
            );
        }
        #[cfg(unix)]
        if spec == "TextLinks" {
            check_text_links(dir.path());
        }
        if spec == "StartupEffects" {
            assert!(dir.path().join("frame003.svg").exists());
            assert!(!dir.path().join("e.txt").exists());
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Plants `TextLinks`' dangling link and write-only file in `dir`, returning whether it could
#[cfg(unix)]
fn plant_text_links(dir: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;

    std::os::unix::fs::symlink("target.txt", dir.join("dangling")).expect("link dangling");
    let wo = dir.join("writeonly.txt");
    std::fs::write(&wo, "old").expect("write writeonly.txt");
    let mut perm = std::fs::metadata(&wo).expect("writeonly.txt").permissions();
    perm.set_mode(0o200);
    std::fs::set_permissions(&wo, perm).expect("make writeonly.txt write-only");
    true
}

#[cfg(not(unix))]
fn plant_text_links(_dir: &Path) -> bool {
    false
}

/// Checks that `TextLinks` wrote through neither the dangling link nor past the write-only mode
#[cfg(unix)]
fn check_text_links(dir: &Path) {
    use std::os::unix::fs::PermissionsExt;

    assert!(!dir.join("target.txt").exists());
    let wo = dir.join("writeonly.txt");
    let mut perm = std::fs::metadata(&wo).expect("writeonly.txt").permissions();
    perm.set_mode(0o600);
    std::fs::set_permissions(&wo, perm).expect("make writeonly.txt readable");
    assert_eq!(std::fs::read_to_string(&wo).expect("writeonly.txt"), "b");
}

/// TLC searches a set the spec writes in the order it was written, and comparing `Any` with
/// a value other than a model value stops it: `"a" \in {Any, "a"}` fails the ASSUME (exit
/// 10) where `"a" \in {"a", Any}` holds (exit 0), as TLC 2026.11.28 answers. The generator
/// keeps that order, so it gives each verdict
#[test]
fn any_before_a_match_stops_the_assume_as_tlc_does() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(dir.path().join("Rj.cfg"), "INIT Init\nNEXT Next\n").expect("write Rj.cfg");
    for (set, want, says) in [
        (
            r#"{Any, "a"}"#,
            10,
            // the value on its own line, as TLC prints it
            "Attempted to compare overridden value ANY with non-overridden value:\n\"a\"",
        ),
        (r#"{"a", Any}"#, 0, "No error has been found"),
    ] {
        std::fs::write(
            dir.path().join("Rj.tla"),
            format!(
                "---- MODULE Rj ----\nEXTENDS TLC\nVARIABLE x\nASSUME \"a\" \\in {set}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
        )
        .expect("write Rj.tla");
        let out = warpspec(&["check", "Rj.tla", "--cpu"])
            .current_dir(dir.path())
            .output()
            .expect("run warpspec");
        assert_eq!(out.status.code(), Some(want), "{set}: {}", stdout(&out));
        assert!(stdout(&out).contains(says), "{set}: {}", stdout(&out));
    }
}

/// An ASSUME on which TLC 1.8.0 with CommunityModules stops with an evaluation error (exit
/// 10), each checked against TLC: `Any` compared, a function where the Java takes a tuple
/// or record, a set whose members TLC cannot compare, and arguments of a type the Java
/// rejects
#[test]
fn review_rejections_exit_as_tlc_does() {
    let mut wrong = Vec::new();
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::create_dir(dir.path().join("adir")).expect("make adir");
    std::fs::write(
        dir.path().join("Rj.cfg"),
        "CONSTANT a_X = a_X\nINIT Init\nNEXT Next\n",
    )
    .expect("write Rj.cfg");
    for assume in [
        r##"Any \in {Any}"##,
        r##"Any \in {1}"##,
        r##"1 \in {Any}"##,
        r##"[Any -> {1}] = {}"##,
        r##"Any = {}"##,
        r##"{} = Any"##,
        r##"a_X = Any"##,
        r##"IOExec([i \in 1 .. 1 |-> "true"]).exitValue = 0"##,
        r##"IOExec(1 :> "true").exitValue = 0"##,
        r##"IOExec([[i \in 1 .. 1 |-> "true"] EXCEPT ![1] = "true"]).exitValue = 0"##,
        r##"IOExecTemplate(<<"echo", "%s">>, [i \in 1 .. 1 |-> "a"]).exitValue = 0"##,
        r##"SVGElemToString([k \in {"name", "attrs", "children", "innerText"} |-> IF k = "name" THEN "g" ELSE IF k = "attrs" THEN [a |-> "1"] ELSE IF k = "children" THEN <<>> ELSE ""]) # """##,
        r##"RandomSubset(0, {1, "a"}) = {}"##,
        r##"RandomSetOfSubsets(0, 0, {1, "a"}) = {}"##,
        r##"SetToSeq(<<1>>) = <<1>>"##,
        r##"CBORDeserialize(1) = 1"##,
        r##"CBORDeserialize("adir") = 1"##,
        r##"CBORSerialize(1, 2)"##,
        r##"CSVRead(1, "#", "nope.csv") = <<>>"##,
        r##"CSVWriteRecord([a |-> 1], "#", 1, "w.csv")"##,
        r##"ChiSquare(1, 2, "0.5")"##,
        r##"ChiSquare(<<1, 2>>, <<1, 2>>, 1)"##,
        r##"ChiSquare(<<1, 2>>, <<1, 2>>, "inf") \/ TRUE"##,
        r##"ChiSquare(<<1, 2>>, <<1, 2>>, "0x") \/ TRUE"##,
        r##"FromCBOR(<<217, 1, 2>> \o ToCBOR(<<(<<"zz">> :> "x") @@ (<<"aa">> :> 1), (<<"zz">> :> 3) @@ (<<"aa">> :> 2)>>)) # {}"##,
    ] {
        std::fs::write(
            dir.path().join("Rj.tla"),
            format!(
                "---- MODULE Rj ----\nEXTENDS Integers, Sequences, SequencesExt, TLC, IOUtils, CBOR, SVG, Statistics, Randomization, CSV\nCONSTANT a_X\nVARIABLE x\nASSUME {assume}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            ),
        )
        .expect("write Rj.tla");
        let out = warpspec(&["check", "Rj.tla", "--cpu"])
            .current_dir(dir.path())
            .output()
            .expect("run warpspec");
        if out.status.code() != Some(10) {
            wrong.push(format!(
                "{assume}: {:?}: {}",
                out.status.code(),
                stdout(&out)
            ));
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// `warpspec check --simulate --seed N` passes the seed on, so a fixed-seed `RandomElement`
/// draw is identical to `warpspec tlc -simulate -seed N`. TLC draws it from the walk's own
/// generator, which the compiled walks asked for by name leave to the interpreter
#[test]
fn check_simulate_seed_reproduces_fixed_seed_random_element() {
    let check = |backend: &str| {
        let out = run(&[
            "check",
            "tests/specs/tlc/SeedVerdict.tla",
            "--simulate",
            "--seed",
            "1",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        (out, v)
    };
    for backend in ["interp", "auto", AUTO_COLD] {
        let (out, v) = check(backend);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(v["trace"][0]["tla"]["x"], "731", "{backend}: {v}");
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (out, v) = check(backend);
        let why = ("generation", "this walk requires the interpreter");
        assert_stopped(backend, &out, &v, why);
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
    }
}

/// Why a compiled search asked for by name declines a model whose answer TLC takes from its
/// effects, from Java internals or from the order it explores states in, which the interpreter
/// alone follows
#[derive(Clone, Copy)]
enum Decline {
    /// It prints, or reads or writes TLC's registers, level or statistics as the search runs
    Effect,
    /// It calls TLCSet where a compiled search never evaluates one
    CheckWrite,
    /// It builds, and its runner stops at the effect it reaches
    EffectReached,
    /// It calls an operator TLC computes in Java, with no known order for its operands
    JavaMethod,
    /// It prints a value that holds a set
    SetPrint,
}

impl Decline {
    /// The kind of the refusal, and what it says
    fn refusal(self) -> (&'static str, &'static str) {
        match self {
            Self::Effect => ("generation", "unsupported effect: "),
            Self::CheckWrite => (
                "generation",
                "TLCSet in an invariant, a PROPERTY or the VIEW",
            ),
            Self::EffectReached => ("runner", "unsupported construct in compiled model"),
            Self::JavaMethod => ("generation", "a Java method without a proven operand plan"),
            Self::SetPrint => (
                "generation",
                "a print of a value holding a set, which TLC prints in its Java form",
            ),
        }
    }
}

/// Asserts that the compiled search, asked for by name as the JIT and as rustc, declines the
/// check `args` describes for `why`, before giving any part of an answer. `startup` is what
/// the spec's constant definitions print first. The caller asserts TLC's answer on [`AUTO_COLD`]
fn assert_compiled_declines(args: &[&str], why: Decline, startup: &[&str]) {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            &["check"][..],
            args,
            &["--cpu", "--cpu-backend", backend, "--json"],
        ]
        .concat());
        let v = json(&out);
        let at = format!("{args:?} {backend}");
        assert_stopped(&at, &out, &v, why.refusal());
        assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
        assert_eq!(v["prints"], serde_json::json!(startup), "{at}: {v}");
    }
}

/// The JSON report and exit code of checking `tla` (module `name`) with `cfg` on `backend`
/// with one worker, written to `dir`
fn check_text(dir: &Path, name: &str, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let spec = dir.join(format!("{name}.tla"));
    let conf = dir.join(format!("{name}.cfg"));
    std::fs::write(&spec, tla).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the config");
    let out = run(&[
        "check",
        spec.to_str().expect("a UTF-8 path"),
        conf.to_str().expect("a UTF-8 path"),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// UndirectedGraphs' ConnectedComponents, whose definition ranges over the infinite
/// `Seq(S)`, is computed as TLC's override computes it, on a graph a state holds and on a
/// constant one. TLC 2026.12.01 with CommunityModules: `Split` and `Const` hold over all 64
/// edge sets of 4 nodes (193 generated, depth 7, with CHECK_DEADLOCK FALSE), and `Apart`
/// fails first on the star `{{1, 2}, {1, 3}, {1, 4}}` (exit 12)
#[test]
fn connected_components_matches_tlcs_override() {
    let tla = "---- MODULE Cc ----
EXTENDS Naturals, FiniteSets, UndirectedGraphs
Nodes == 1..4
Edges == {{a, b} : a \\in Nodes, b \\in Nodes} \\ {{n} : n \\in Nodes}
Fixed == [node |-> Nodes, edge |-> {{1, 2}, {3}}]
VARIABLES es, cc
Init == es = {} /\\ cc = ConnectedComponents([node |-> Nodes, edge |-> {}])
Next == \\E e \\in Edges \\ es :
          /\\ es' = es \\cup {e}
          /\\ cc' = ConnectedComponents([node |-> Nodes, edge |-> es'])
Split == Cardinality(cc) >= 2 \\/ Cardinality(es) >= 3
Apart == ~IsStronglyConnected([node |-> Nodes, edge |-> es])
Const == ConnectedComponents(Fixed) = {{1, 2}, {3}, {4}}
====
";
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("Cc.tla");
    let spec = spec.to_str().expect("a UTF-8 path");
    let (code, v) = check_text(
        dir.path(),
        "Cc",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Split Const\nCHECK_DEADLOCK FALSE\n",
        AUTO_COLD,
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (64, 193, 7), "{v}");
    assert_compiled_declines(&[spec], Decline::JavaMethod, &[]);

    let (code, v) = check_text(
        dir.path(),
        "Cc",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Apart\n",
        AUTO_COLD,
    );
    assert_eq!(code, Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Apart", "{v}");
    assert_eq!(counts(&v), (23, 38, 4), "{v}");
    let trace: Vec<&str> = v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("no trace: {v}"))
        .iter()
        .map(|s| s["tla"]["es"].as_str().unwrap_or_default())
        .collect();
    assert_eq!(
        trace,
        [
            "{}",
            "{{1, 2}}",
            "{{1, 2}, {1, 3}}",
            "{{1, 2}, {1, 3}, {1, 4}}"
        ],
        "{v}"
    );
    assert_compiled_declines(&[spec], Decline::JavaMethod, &[]);
}

/// An IF between two sequences of records whose joined type needs more words than either
/// arm's carrier, as KeyValueStore's MCKVsnap builds: each arm is recast to the joined type.
/// TLC 2026.12.01: `Inv` fails at depth 13 on x = 0 after 13 generated and 13 distinct states
#[test]
fn an_if_between_sequences_joins_into_a_wider_carrier() {
    let tla = "---- MODULE IfJoin ----
EXTENDS Naturals, Sequences
VARIABLES x, a, b
Init == x = 0 /\\ a = <<>> /\\ b = <<>>
Next == /\\ x' = (x + 1) % 4
        /\\ a' = IF Len(a) < 12 THEN Append(a, [op |-> \"r\", v |-> x]) ELSE a
        /\\ b' = IF Len(b) < 3 THEN Append(b, [op |-> IF x = 1 THEN \"w\" ELSE \"r\", v |-> x]) ELSE b
Pick == IF x = 0 THEN a ELSE b
Inv == Len(Pick) = 0 \\/ Pick[Len(Pick)].v # 3 \\/ Len(Pick) # 12
====
";
    let dir = tempfile::tempdir().expect("a temporary directory");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check_text(
            dir.path(),
            "IfJoin",
            tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            backend,
        );
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let xs: Vec<&str> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("{backend}: no trace: {v}"))
            .iter()
            .map(|s| s["tla"]["x"].as_str().unwrap_or_default())
            .collect();
        assert_eq!(xs.len(), 13, "{backend}: {v}");
        assert_eq!(xs.last(), Some(&"0"), "{backend}: {v}");
        let s = &v["runner"]["stopped_bfs"];
        assert_eq!(
            (s["distinct"].as_u64(), s["generated"].as_u64()),
            (Some(13), Some(13)),
            "{backend}: {v}"
        );
    }
}

/// TLC drops a CONSTRAINT or ACTION_CONSTRAINT its startup folded to TRUE, so no engine asks its
/// body again, which here would prune the violation or print on every state. Constraints after
/// it still prune, in a search and in a random walk
#[test]
fn a_constraint_startup_folded_to_true_reaches_no_engine() {
    let folded = "---- MODULE Folded ----
EXTENDS TLC, TLCExt, Naturals
VARIABLE x
C == TLCGetOrDefault(1, TRUE)
ASSUME TLCSet(1, FALSE)
Below == x < 2
BelowStep == x' < 2
Init == x = 0
Next == x' = 1 - x
Climb == x' = x + 1
Safe == x = 0
====
";
    let printing = "---- MODULE Printing ----
EXTENDS TLC, Naturals
VARIABLE x
C == PrintT(\"c\") /\\ TRUE
Init == x = 0
Next == x < 2 /\\ x' = x + 1
====
";
    let dir = tempfile::tempdir().expect("a temporary directory");
    // each expected answer is TLC's (2026.11.28, one worker): exit, result, (distinct,
    // generated, depth), the trace's x values and what it printed
    type Expected<'a> = (i32, &'a str, (u64, u64, u64), &'a [i64], &'a [&'a str]);
    let mut cases: Vec<(&str, &str, String, Expected<'_>)> = Vec::new();
    for field in ["CONSTRAINT", "ACTION_CONSTRAINT"] {
        cases.push((
            "Folded",
            folded,
            format!("INIT Init\nNEXT Next\n{field} C\nINVARIANT Safe\n"),
            (12, "violation", (2, 2, 2), &[0, 1], &[]),
        ));
        cases.push((
            "Printing",
            printing,
            format!("INIT Init\nNEXT Next\n{field} C\n"),
            (11, "deadlock", (3, 3, 3), &[0, 1, 2], &["\"c\""]),
        ));
    }
    for kept in ["CONSTRAINTS C Below", "ACTION_CONSTRAINTS C BelowStep"] {
        cases.push((
            "Folded",
            folded,
            format!("INIT Init\nNEXT Climb\n{kept}\nCHECK_DEADLOCK FALSE\n"),
            (0, "ok", (2, 3, 2), &[], &[]),
        ));
    }
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "auto", "jit", "rustc"]) {
        for (name, tla, cfg, (exit, result, stats, xs, prints)) in &cases {
            let what = format!("{backend}: {cfg}");
            let (code, v) = check_text(dir.path(), name, tla, cfg, backend);
            assert_eq!(code, Some(*exit), "{what}: {v}");
            assert_eq!(v["result"], *result, "{what}: {v}");
            assert_eq!(counts(&v), *stats, "{what}: {v}");
            assert_eq!(trace_xs(&v), *xs, "{what}: {v}");
            assert_eq!(printed(&v), *prints, "{what}: {v}");
        }
    }
    // a random walk along the one behavior each cfg allows
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        for mode in ["--simulate", "--generate"] {
            for (name, _, cfg, (exit, result, _, xs, prints)) in &cases[..4] {
                let what = format!("{backend} {mode}: {cfg}");
                let (tla, config) = (format!("{name}.tla"), format!("{name}.cfg"));
                std::fs::write(dir.path().join(&config), cfg).unwrap();
                let out = warpspec(&["check", &tla, &config, mode])
                    .args(["--num-traces", "1", "--depth", "5", "--seed", "1"])
                    .args(["--cpu", "--cpu-backend", backend, "--json"])
                    .current_dir(dir.path())
                    .output()
                    .expect("run warpspec");
                let v = json(&out);
                assert_eq!(out.status.code(), Some(*exit), "{what}: {v}");
                assert_eq!(v["result"], *result, "{what}: {v}");
                assert_eq!(trace_xs(&v), *xs, "{what}: {v}");
                assert_eq!(printed(&v), *prints, "{what}: {v}");
            }
        }
    }
}

/// The value of x in each state of a report's trace, none without a trace
fn trace_xs(v: &Value) -> Vec<i64> {
    (v["trace"].as_array().into_iter().flatten())
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// The lines a report says the spec printed
fn printed(v: &Value) -> Vec<&str> {
    (v["prints"].as_array().into_iter().flatten())
        .map(|p| p.as_str().expect("a line"))
        .collect()
}

/// A warm run evaluates nothing of the spec, so only a pass with no print, write, finalizer,
/// graph dump or violation leaves an entry for one. Each other check leaves its compiled image
/// alone, and the next one gives the same answer and prints again
#[test]
fn only_a_pass_without_effects_leaves_a_warm_startup_entry() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("Warm.tla");
    std::fs::write(
        &spec,
        "---- MODULE Warm ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 6\nSmall == x < 3\nPost == TLCGet(\"distinct\") = 6\n\
         Loud == x = 5 => PrintT(\"five\")\n====\n",
    )
    .expect("write the spec");
    let dot = dir.path().join("graph.dot");
    let dump = ["--dump-dot", dot.to_str().expect("a UTF-8 path")];
    let walks = ["--simulate", "--traces", "2", "--depth", "4", "--seed", "1"];
    // the cfg's extra lines and the flags, then the engine, exit code, result and prints, and
    // whether an entry is left
    for (at, (extra, flags, (engine, exit, result, prints), kept)) in [
        ("", &[][..], ("jit", 0, "ok", &[][..]), true),
        ("", &walks, ("jit", 0, "ok", &[]), true),
        ("INVARIANT Small", &[], ("jit", 12, "violation", &[]), false),
        (
            "INVARIANT Small",
            &walks,
            ("jit", 12, "violation", &[]),
            false,
        ),
        ("POSTCONDITION Post", &[], ("jit", 0, "ok", &[]), false),
        (
            "INVARIANT Loud",
            &[],
            ("interp", 0, "ok", &["\"five\""]),
            false,
        ),
        ("", &dump, ("jit", 0, "ok", &[]), false),
    ]
    .into_iter()
    .enumerate()
    {
        let what = format!("{extra} {flags:?}");
        let cfg = dir.path().join(format!("Warm{at}.cfg"));
        std::fs::write(&cfg, format!("INIT Init\nNEXT Next\n{extra}\n")).expect("write the cfg");
        let cache = dir.path().join(format!("cache{at}"));
        let entries = || std::fs::read_dir(cache.join("v1/warm")).map_or(0, |d| d.count());
        for _ in 0..2 {
            let out = warpspec(&["check", spec.to_str().unwrap(), cfg.to_str().unwrap()])
                .args(["--cpu", "--cpu-backend", "auto", "--json", "--cache-dir"])
                .arg(&cache)
                .args(flags)
                .env("WARPSPEC_TIER0", "off")
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(exit), "{what}: {v}");
            assert_eq!(v["result"], result, "{what}: {v}");
            assert_eq!(printed(&v), prints, "{what}: {v}");
            assert_eq!(v["cpu_backend"], engine, "{what}: {v}");
            assert_eq!(entries(), usize::from(kept), "{what}: {v}");
        }
    }
}

/// Init's second branch divides by zero after `x = 0` passes `Inv`, so TLC stops with exit 75
/// and `(1, 1, 1)`; spilling Init's level (with or without `--checkpoint`) must keep that stop
#[test]
fn init_fault_stops_when_init_spills_with_or_without_checkpoint() {
    let spec = "tests/specs/tlc/InitFaultPasses.tla";
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {v}");
        assert_eq!(v["result"], "error", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{backend}: {v}");
        let totals = closing(&v);
        assert_eq!(totals["generated"], 1, "{backend}: {v}");
        assert_eq!(totals["distinct"], 1, "{backend}: {v}");
        assert!(v["trace"].is_null(), "{backend}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{v}");
        }
    }

    let dir = tempfile::tempdir().expect("temp dir");
    let sp1 = dir.path().join("spill-1");
    let sp2 = dir.path().join("spill-2");
    let ck = dir.path().join("ck");
    let (sp1_s, sp2_s, ck_s) = (
        sp1.to_str().unwrap(),
        sp2.to_str().unwrap(),
        ck.to_str().unwrap(),
    );
    for (label, extra, ck_mode) in [
        ("auto-ram-0", vec!["--auto-ram", "0"], None),
        (
            "spill-ram-0",
            vec!["--spill", sp1_s, "--spill-ram", "0"],
            None,
        ),
        (
            "spill-checkpoint",
            vec!["--spill", sp2_s, "--spill-ram", "0", "--checkpoint", ck_s],
            Some("spill"),
        ),
    ] {
        let mut args = vec![
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--json",
        ];
        args.extend(extra);
        let out = run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(75), "{label}: {v}");
        assert_eq!(v["result"], "error", "{label}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{label}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{label}: {v}");
        assert_eq!(v["runner"]["index"]["kind"], "spill", "{label}: {v}");
        let totals = closing(&v);
        assert_eq!(totals["generated"], 1, "{label}: {v}");
        assert_eq!(totals["distinct"], 1, "{label}: {v}");
        assert!(v["trace"].is_null(), "{label}: {v}");
        if let Some(mode) = ck_mode {
            assert_eq!(v["checkpoint"]["mode"], mode, "{label}: {v}");
        }
    }
}

/// Under `--continue`, `ContinueKinds` meets `Boom`'s Assert expanding `x = 1` before `Inv`'s
/// evaluation error on `x = 3`, so TLC stops with exit 14 (`Boom`); spilling under `--auto-ram 0`
/// must preserve that exact stop order rather than falling back to the evaluation error
#[test]
fn spilled_continue_keeps_tlc_stop_order_on_continue_kinds() {
    let spec = "tests/specs/tlc/ContinueKinds.tla";
    for (backend, extra, expect_spill) in [
        (AUTO_COLD, &[][..], false),
        ("interp", &[][..], false),
        ("jit", &[][..], false),
        ("jit", &["--auto-ram", "0"][..], true),
    ] {
        let mut args = vec![
            "check",
            spec,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--continue",
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        let v = json(&out);
        let at = format!("{backend} {extra:?}");
        assert_eq!(out.status.code(), Some(14), "{at}: {v}");
        assert_eq!(v["result"], "error", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "assert", "{at}: {v}");
        assert_eq!(v["error"]["action"], "Boom", "{at}: {v}");
        assert_eq!(trace_xs(&v), [0, 1], "{at}: {v}");
        let totals = closing(&v);
        assert_eq!(totals["generated"], 3, "{at}: {v}");
        assert_eq!(totals["distinct"], 3, "{at}: {v}");
        assert_eq!(totals["depth"], 2, "{at}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
        }
        if expect_spill {
            assert_eq!(v["runner"]["index"]["kind"], "spill", "{at}: {v}");
        }
    }
}

/// Constrained `MC_EWD998_big_N2` keeps TLC's exact per-action coverage and pruned count
/// across backends and between 1 and 4 threads
#[test]
fn coverage_of_constrained_ewd998_matches_tlc_on_one_and_four_threads() {
    let spec = "specs/ewd998/MC_EWD998_big.tla";
    let cfg = "specs/ewd998/MC_EWD998_big_N2.cfg";
    let plain = json(&run(&[
        "check",
        spec,
        cfg,
        "--cpu",
        "--cpu-backend",
        "jit",
        "--threads",
        "4",
        "--json",
    ]));
    assert_eq!(plain["exit_code"], 0, "{plain}");
    assert_eq!(counts(&plain), (16_354, 83_308, 35), "{plain}");
    assert!(plain["coverage"].is_null(), "{plain}");

    let expected_rows = serde_json::json!([
        ["Init", 32, 32],
        ["InitiateProbe", 140, 26_528],
        ["PassToken", 822, 1_562],
        ["SendMsg", 3_821, 15_777],
        ["RecvMsg", 3_284, 23_632],
        ["Deactivate", 8_255, 15_777]
    ]);
    for (backend, threads) in [
        (AUTO_COLD, "1"),
        ("interp", "1"),
        ("jit", "1"),
        ("jit", "4"),
    ] {
        let out = run(&[
            "check",
            spec,
            cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            threads,
            "--coverage",
            "--json",
        ]);
        let v = json(&out);
        let at = format!("{backend} t={threads}");
        assert_eq!(out.status.code(), Some(0), "{at}: {v}");
        assert_eq!(counts(&v), (16_354, 83_308, 35), "{at}: {v}");
        assert_eq!(v["coverage_constraint_pruned"], 4_385, "{at}: {v}");
        let rows: Vec<Value> = v["coverage"]
            .as_array()
            .expect("coverage rows")
            .iter()
            .map(|a| serde_json::json!([a["action"], a["distinct"], a["generated"]]))
            .collect();
        assert_eq!(Value::Array(rows), expected_rows, "{at}: {v}");
        let distinct_sum: u64 = v["coverage"]
            .as_array()
            .unwrap()
            .iter()
            .map(|a| a["distinct"].as_u64().unwrap())
            .sum();
        assert_eq!(distinct_sum, 16_354, "{at}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
        }
    }
}

/// DOT dumps stay byte-identical between 1 and 4 threads on wide levels (`MC_EWD998_big_N2`)
/// and keep exact node, edge, and state counts on `SYMMETRY` safety models (`MCVoting`)
#[test]
fn dump_dot_and_states_cover_symmetry_and_multi_thread_parity() {
    let dir = tempfile::tempdir().expect("temp dir");
    let ewd_spec = "specs/ewd998/MC_EWD998_big.tla";
    let ewd_cfg = "specs/ewd998/MC_EWD998_big_N2.cfg";
    let dot1 = dir.path().join("ewd-t1.dot");
    let dot4 = dir.path().join("ewd-t4.dot");
    for (threads, path) in [("1", &dot1), ("4", &dot4)] {
        let out = run(&[
            "check",
            ewd_spec,
            ewd_cfg,
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            threads,
            "--dump-dot",
            path.to_str().unwrap(),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "t={threads}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "t={threads}: {v}");
        assert_eq!(counts(&v), (16_354, 83_308, 35), "t={threads}: {v}");
        assert_eq!(v["dump_dot"]["nodes"], 16_354, "t={threads}: {v}");
        assert_eq!(v["dump_dot"]["edges"], 78_891, "t={threads}: {v}");
    }
    assert_eq!(
        std::fs::read(&dot1).expect("read t1 dot"),
        std::fs::read(&dot4).expect("read t4 dot"),
        "1-thread and 4-thread DOT dumps must match byte for byte"
    );

    let sym_spec = "specs/sym/Paxos/MCVoting.tla";
    let sym_cfg = "specs/sym/Paxos/MCVoting.cfg";
    for backend in [AUTO_COLD, "interp", "jit"] {
        let dot = dir.path().join(format!("voting-{backend}.dot"));
        let out = run(&[
            "check",
            sym_spec,
            sym_cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--dump-dot",
            dot.to_str().unwrap(),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend} dot: {v}");
        assert_eq!(counts(&v), (77, 451, 11), "{backend} dot: {v}");
        assert_eq!(v["dump_dot"]["nodes"], 77, "{backend} dot: {v}");
        assert_eq!(v["dump_dot"]["edges"], 450, "{backend} dot: {v}");
        assert!(
            std::fs::read_to_string(&dot)
                .expect("read dot")
                .starts_with("strict digraph DiskGraph {"),
            "{backend} dot header"
        );

        let states = dir.path().join(format!("voting-{backend}.states"));
        let out = run(&[
            "check",
            sym_spec,
            sym_cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--dump-states",
            states.to_str().unwrap(),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend} states: {v}");
        assert_eq!(counts(&v), (77, 451, 11), "{backend} states: {v}");
        assert_eq!(v["dump_states"]["states"], 77, "{backend} states: {v}");
        let body = std::fs::read_to_string(&states).expect("read states");
        assert!(body.contains("State 77:\n"), "{backend} states 77");
        assert!(!body.contains("State 78:\n"), "{backend} states 78");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{v}");
        }
    }
    assert_eq!(
        std::fs::read(dir.path().join("voting-interp.dot")).expect("interp dot"),
        std::fs::read(dir.path().join("voting-jit.dot")).expect("jit dot"),
        "MCVoting DOT dumps must match between interp and jit"
    );
    assert_eq!(
        std::fs::read(dir.path().join("voting-interp.states")).expect("interp states"),
        std::fs::read(dir.path().join("voting-jit.states")).expect("jit states"),
        "MCVoting states dumps must match between interp and jit"
    );
}

/// A violated temporal property under `--coverage` still reports per-action coverage rows, as
/// TLC 2026.12.27 prints them with `-coverage 1`: 2:2 and 2:3
#[test]
fn liveness_violation_reports_coverage_rows() {
    let spec = "tests/specs/tier0_liveness/Counter.tla";
    let cfg = "tests/specs/tier0_liveness/CounterUnfair.cfg";
    for backend in [AUTO_COLD, "interp", "jit"] {
        let out = run(&[
            "check",
            spec,
            cfg,
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--coverage",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {v}");
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["violation"]["kind"], "temporal", "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Done", "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 3, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 3, "{backend}: {v}");
        let rows: Vec<Value> = v["coverage"]
            .as_array()
            .expect("coverage rows")
            .iter()
            .map(|a| serde_json::json!([a["action"], a["distinct"], a["generated"]]))
            .collect();
        assert_eq!(
            Value::Array(rows),
            // TLC counts the steps it takes again to print the lasso
            serde_json::json!([["Init", 2, 2], ["Next", 2, 3]]),
            "{backend}: {v}"
        );
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{v}");
        }
    }
}

/// Config substitutions (`C <- x`, `x <- Two`, cyclic `C <- Back`, `C <- Pass` with `Pass = 0`,
/// and `C <- GuardShown`), `VIEW` refusals (`VIEW x`, `VIEW ViewOf`, `--skip-liveness`),
/// `VIEW` errors during Init beside a temporal `PROPERTY`, and module-scoped `ViewOp <-[Sub] Rep`
/// follow TLC's rules across backends
#[test]
fn cfg_substitutions_and_view_rules_follow_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();

    let subst_tla = d.join("Subst.tla");
    std::fs::write(
        &subst_tla,
        "---- MODULE Subst ----
EXTENDS Naturals, TLC
CONSTANT C
VARIABLE x
Init == x \\in 0..2
Next == x < 3 /\\ x' = x + 1
Pass == x
Two == 1 + 1
Uses == C >= 0
GuardShown == IF TRUE THEN PrintT(1) ELSE x
Back == C
====
",
    )
    .unwrap();
    let run_cfg = |spec: &Path, cfg_name: &str, cfg_body: &str, backend: &str, extra: &[&str]| {
        let cfg = d.join(cfg_name);
        std::fs::write(&cfg, cfg_body).unwrap();
        let mut args = vec![
            "check",
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        (out.status.code(), json(&out))
    };

    for backend in [AUTO_COLD, "interp", "jit"] {
        let (code, v) = run_cfg(
            &subst_tla,
            "SubstCx.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT C <- x\nINVARIANT Uses\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(151), "C<-x {backend}: {v}");
        assert_eq!(v["result"], "stopped", "C<-x {backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "C<-x {backend}: {v}");
        assert_eq!(
            v["error"]["message"],
            "The configuration file substitutes for C with the undefined identifier x.",
            "C<-x {backend}: {v}"
        );

        let (code, v) = run_cfg(
            &subst_tla,
            "SubstXTwo.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT C = 1\nCONSTANT x <- Two\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(151), "x<-Two {backend}: {v}");
        assert_eq!(v["result"], "stopped", "x<-Two {backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "x<-Two {backend}: {v}");
        assert_eq!(
            v["error"]["message"],
            "In the configuration file, the identifier x does not appear in the specification.",
            "x<-Two {backend}: {v}"
        );

        let (code, v) = run_cfg(
            &subst_tla,
            "SubstBack.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT C <- Back\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(1), "C<-Back {backend}: {v}");
        assert_eq!(v["result"], "stopped", "C<-Back {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "C<-Back {backend}: {v}"
        );

        let (code, v) = run_cfg(
            &subst_tla,
            "SubstPassZero.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT C <- Pass\nCONSTANT Pass = 0\nINVARIANT Uses\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(0), "C<-Pass=0 {backend}: {v}");
        assert_eq!(counts(&v), (4, 6, 2), "C<-Pass=0 {backend}: {v}");
        assert_eq!(printed(&v), Vec::<&str>::new(), "C<-Pass=0 {backend}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "C<-Pass=0: {v}");
        }

        let (code, v) = run_cfg(
            &subst_tla,
            "SubstGuardShown.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT C <- GuardShown\nINVARIANT Uses\n",
            backend,
            &[],
        );
        if backend == "jit" {
            assert_eq!(code, Some(1), "GuardShown jit: {v}");
            assert_eq!(v["result"], "stopped", "GuardShown jit: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "GuardShown jit: {v}");
            assert_eq!(printed(&v), ["1"], "GuardShown jit: {v}");
        } else {
            assert_eq!(code, Some(75), "GuardShown {backend}: {v}");
            assert_eq!(v["result"], "error", "GuardShown {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "evaluation",
                "GuardShown {backend}: {v}"
            );
            assert_eq!(v["error"]["invariant"], "Uses", "GuardShown {backend}: {v}");
            assert_eq!(printed(&v), ["1", "1"], "GuardShown {backend}: {v}");
        }
    }

    let view_init_live_tla = d.join("ViewInitLive.tla");
    std::fs::write(
        &view_init_live_tla,
        "---- MODULE ViewInitLive ----
EXTENDS Naturals, Sequences
VARIABLES x, tag, hist
Init == x \\in {1, 2, 3, 0} /\\ tag \\in {\"a\", \"b\"} /\\ hist = <<>>
Next == x < 3 /\\ x' = x + 1 /\\ UNCHANGED tag /\\ hist' = Append(hist, x)
W == [i \\in 0..2 |-> i * 10]
Picky == W[x]
Live == <>(x = 2)
====
",
    )
    .unwrap();
    for backend in [AUTO_COLD, "interp", "jit"] {
        let (code, v) = run_cfg(
            &view_init_live_tla,
            "ViewInitLive.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW Picky\nPROPERTY Live\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(75), "ViewInitLive {backend}: {v}");
        assert_eq!(v["result"], "error", "ViewInitLive {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "view_evaluation",
            "ViewInitLive {backend}: {v}"
        );
        let totals = closing(&v);
        assert_eq!(totals["generated"], 7, "ViewInitLive {backend}: {v}");
        assert_eq!(totals["distinct"], 3, "ViewInitLive {backend}: {v}");
        assert_eq!(totals["depth"], 1, "ViewInitLive {backend}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "ViewInitLive: {v}");
        }
    }

    let view_refuse_tla = d.join("ViewRefuse.tla");
    std::fs::write(
        &view_refuse_tla,
        "---- MODULE ViewRefuse ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES x, n, p
Init == x = 0 /\\ n = 0 /\\ p \\in P
Next == x' = 1 - x /\\ n' = (n + 1) % 3 /\\ p' = p
View == x
ViewOf(a) == a
Spec == Init /\\ [][Next]_<<x, n, p>> /\\ WF_<<x, n, p>>(Next)
Live == []<>(x = 1)
====
",
    )
    .unwrap();
    for backend in [AUTO_COLD, "interp", "jit"] {
        let (code, v) = run_cfg(
            &view_refuse_tla,
            "ViewRefuseX.cfg",
            "INIT Init\nNEXT Next\nCONSTANT P = {p1, p2}\nVIEW x\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(151), "VIEW x {backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "VIEW x {backend}: {v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap_or_default()
                .contains("The view function x specified in the configuration file"),
            "VIEW x {backend}: {v}"
        );

        let (code, v) = run_cfg(
            &view_refuse_tla,
            "ViewRefuseArgs.cfg",
            "INIT Init\nNEXT Next\nCONSTANT P = {p1, p2}\nVIEW ViewOf\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(151), "VIEW ViewOf {backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "VIEW ViewOf {backend}: {v}");
        assert_eq!(
            v["error"]["message"],
            "TLC requires view function not to take any argument, but one was given: ViewOf",
            "VIEW ViewOf {backend}: {v}"
        );

        let (code, v) = run_cfg(
            &view_refuse_tla,
            "ViewSkipLive.cfg",
            "SPECIFICATION Spec\nCONSTANT P = {p1, p2}\nVIEW View\nPROPERTY Live\n",
            backend,
            &["--skip-liveness"],
        );
        assert_eq!(code, Some(0), "skip-liveness {backend}: {v}");
        assert_eq!(counts(&v), (2, 4, 2), "skip-liveness {backend}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "skip-liveness: {v}");
        }
    }

    std::fs::write(
        d.join("Sub.tla"),
        "---- MODULE Sub ----
EXTENDS Naturals
VARIABLE x
ViewOp == x
Rep == x \\div 2
====
",
    )
    .unwrap();
    let scoped_tla = d.join("ScopedView.tla");
    std::fs::write(
        &scoped_tla,
        "---- MODULE ScopedView ----
EXTENDS Sub
Init == x \\in 0..2
Next == x < 3 /\\ x' = x + 1
====
",
    )
    .unwrap();
    for backend in [AUTO_COLD, "interp", "jit"] {
        let (code, v) = run_cfg(
            &scoped_tla,
            "ScopedSub.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW ViewOp\nCONSTANT ViewOp <-[Sub] Rep\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(0), "ViewOp<-[Sub] {backend}: {v}");
        assert_eq!(counts(&v), (4, 6, 2), "ViewOp<-[Sub] {backend}: {v}");
        assert_eq!(v["stats"]["init"], 3, "ViewOp<-[Sub] {backend}: {v}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "ViewOp<-[Sub]: {v}");
        }

        let (code, v) = run_cfg(
            &scoped_tla,
            "ScopedGlobal.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW ViewOp\nCONSTANT ViewOp <- Rep\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(0), "ViewOp<-Rep {backend}: {v}");
        assert_eq!(counts(&v), (2, 5, 1), "ViewOp<-Rep {backend}: {v}");
        assert_eq!(v["stats"]["init"], 2, "ViewOp<-Rep {backend}: {v}");

        let (code, v) = run_cfg(
            &scoped_tla,
            "ScopedConst.cfg",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW ViewOp\nCONSTANT ViewOp <-[Sub] Rep\nCONSTANT ViewOp = 0\n",
            backend,
            &[],
        );
        assert_eq!(code, Some(151), "ViewOp=0 {backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "ViewOp=0 {backend}: {v}");
        assert_eq!(
            v["error"]["message"], "The view function ViewOp cannot be a constant.",
            "ViewOp=0 {backend}: {v}"
        );
    }
}

#[test]
fn startup_prints_and_unseeded_random_element_bypass_warm_cache() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let cfg = dir.path().join("Main.cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write cfg");
    let walks = [
        "--simulate",
        "--traces",
        "2",
        "--depth",
        "4",
        "--seed",
        "42",
    ];

    for (name, assume, flags, want_prints, want_hit_second) in [
        (
            "printt",
            r#"ASSUME PrintT("hi")"#,
            &[][..],
            &["\"hi\""][..],
            true,
        ),
        (
            "print2",
            r#"ASSUME Print("a", 1) = 1"#,
            &[],
            &["\"a\"  1"],
            true,
        ),
        (
            "unseeded",
            r"ASSUME RandomElement({1, 2}) \in {1, 2}",
            &[],
            &[],
            true,
        ),
        (
            "seeded",
            r"ASSUME RandomElement({1, 2}) \in {1, 2}",
            &walks,
            &[],
            true,
        ),
    ] {
        let spec = dir.path().join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{assume}\n\
                 Init == x = 0\nNext == x' = x\n====\n"
            ),
        )
        .expect("write spec");
        let cache = dir.path().join(format!("cache_{name}"));
        let warm_entries = || std::fs::read_dir(cache.join("v1/warm")).map_or(0, |d| d.count());
        let mut keys = Vec::new();
        for pass in 0..2 {
            let out = warpspec(&["check", spec.to_str().unwrap(), cfg.to_str().unwrap()])
                .args(["--cpu", "--cpu-backend", "auto", "--threads", "1", "--json"])
                .arg("--cache-dir")
                .arg(&cache)
                .args(flags)
                .env("WARPSPEC_TIER0", "off")
                .output()
                .expect("run warpspec");
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{name} pass {pass}: {v}");
            assert_eq!(v["result"], "ok", "{name} pass {pass}: {v}");
            assert_eq!(printed(&v), want_prints, "{name} pass {pass}: {v}");
            assert_eq!(warm_entries(), 0, "{name} pass {pass}: {v}");
            let key = v["cache"]["key"].as_str().expect("cache key").to_string();
            assert_eq!(
                v["cache"]["hit"],
                pass == 1 && want_hit_second,
                "{name} pass {pass}: {v}"
            );
            keys.push(key);
        }
        assert_eq!(keys[0], keys[1], "{name}: code key");

        if flags.is_empty() {
            for backend in ["interp", harness::AUTO_COLD, "jit"] {
                let out = run(&[
                    "check",
                    spec.to_str().unwrap(),
                    cfg.to_str().unwrap(),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "1",
                    "--no-cache",
                    "--json",
                ]);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(0), "{name} on {backend}: {v}");
                assert_eq!(counts(&v), (1, 2, 1), "{name} on {backend}: {v}");
                assert_eq!(printed(&v), want_prints, "{name} on {backend}: {v}");
            }
        }
    }

    let draw_spec = dir.path().join("DrawInit.tla");
    std::fs::write(
        &draw_spec,
        "---- MODULE DrawInit ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         C == RandomElement(1..1000000)\nInit == x = C\nNext == x' = x\n====\n",
    )
    .expect("write DrawInit");
    let draw_cache = dir.path().join("cache_draw");
    let mut draw_keys = Vec::new();
    for pass in 0..2 {
        let out = warpspec(&["check", draw_spec.to_str().unwrap(), cfg.to_str().unwrap()])
            .args(["--cpu", "--cpu-backend", "auto", "--threads", "1", "--json"])
            .arg("--cache-dir")
            .arg(&draw_cache)
            .env("WARPSPEC_TIER0", "off")
            .output()
            .expect("run DrawInit");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "DrawInit pass {pass}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "DrawInit pass {pass}: {v}");
        assert_eq!(v["cache"]["hit"], false, "DrawInit pass {pass}: {v}");
        assert_eq!(
            std::fs::read_dir(draw_cache.join("v1/warm")).map_or(0, |d| d.count()),
            0,
            "DrawInit warm entries: {v}"
        );
        draw_keys.push(
            v["cache"]["key"]
                .as_str()
                .expect("DrawInit cache key")
                .to_string(),
        );
    }
    assert_ne!(
        draw_keys[0], draw_keys[1],
        "unseeded RandomElement in Init must redraw a distinct code cache key"
    );

    // Seeded BFS through `warpspec tlc -seed 42` reproduces its startup draw across all backends
    let seeded_bfs = dir.path().join("SeededBfs.tla");
    std::fs::write(
        &seeded_bfs,
        "---- MODULE SeededBfs ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         ASSUME RandomElement({1, 2}) \\in {1, 2}\n\
         Init == x = 0\nNext == x' = x\n====\n",
    )
    .expect("write SeededBfs");
    for backend in ["interp", "auto", "jit"] {
        let out = warpspec(&[
            "tlc",
            "-workers",
            "1",
            "-seed",
            "42",
            "-config",
            cfg.to_str().unwrap(),
            seeded_bfs.to_str().unwrap(),
        ])
        .env("WARPSPEC_CPU_BACKEND", backend)
        .output()
        .expect("run seeded bfs");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "seeded bfs {backend}: {text}");
        assert!(
            text.contains("2 states generated, 1 distinct states found"),
            "seeded bfs {backend}: {text}"
        );
    }
}

#[test]
fn sparse_var_widens_existing_rec_field_from_rec_source() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = dir.path().join("SparseWiden.tla");
    let cfg = dir.path().join("SparseWiden.cfg");
    let body = r#"
EXTENDS Naturals
VARIABLES dst, src
Init ==
    /\ dst \in {{[a |-> 0], [b |-> x]} : x \in 0..300}
    /\ src \in {{[a |-> x]} : x \in 0..300}
Next ==
    /\ dst' = dst \cup src
    /\ src' = src
"#;
    std::fs::write(&spec, format!("---- MODULE SparseWiden ----{body}====\n")).expect("write spec");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("write cfg");

    for backend in ["interp", AUTO_COLD, "jit"] {
        let out = run(&[
            "check",
            spec.to_str().unwrap(),
            cfg.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (180901, 271502, 2), "{backend}: {v}");
    }
}
