//! A model written in C against the model ABI (tests/fixtures/diehard.c), compiled into a
//! shared library and run by `gen-cpu-bfs --lib`: counts, verdicts and the counterexample
//! trace must match TLC's. Only a runner built with the `dynamic` feature loads one
#![cfg(feature = "dynamic")]

#[path = "support/runner.rs"]
mod runner;

use std::path::{Path, PathBuf};
use std::process::Command;

use runner::warpspec_host;
use serde_json::Value;

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

/// `diehard.c` built into a shared library with `$CC` (else `cc`) and `defines`
fn build(name: &str, defines: &[&str]) -> PathBuf {
    build_from("diehard.c", name, defines)
}

/// The fixture `source` built into a shared library named `name`, as [`build`]
fn build_from(source: &str, name: &str, defines: &[&str]) -> PathBuf {
    build_against("../../include", source, name, defines)
}

/// [`build_from`] with the header in `include`, a directory under the fixtures
fn build_against(include: &str, source: &str, name: &str, defines: &[&str]) -> PathBuf {
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("model_abi").join(format!("{name}.{}", std::env::consts::DLL_EXTENSION));
    std::fs::create_dir_all(out.parent().unwrap()).unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let mut cmd = Command::new(&cc);
    cmd.args(["-std=c11", "-O2", "-shared", "-fPIC", "-I"]).arg(fixtures().join(include)).args(defines).arg(fixtures().join(source)).arg("-o").arg(&out);
    let res = cmd.output().unwrap_or_else(|e| panic!("run {cc}: {e}"));
    assert!(res.status.success(), "{cc} failed: {}", String::from_utf8_lossy(&res.stderr));
    out
}

fn host(args: &[&str]) -> (bool, Value, String) {
    host_in(Path::new("."), args)
}

/// `warpspec-host` with `args`, run in `dir`
fn host_in(dir: &Path, args: &[&str]) -> (bool, Value, String) {
    let out = warpspec_host().args(args).current_dir(dir).env_remove("RUST_BACKTRACE").output().expect("run warpspec-host");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let json = stdout.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    (out.status.success(), json, String::from_utf8_lossy(&out.stderr).into_owned())
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

#[test]
fn c_model_matches_tlc_counts() {
    let lib = build("diehard", &[]);
    let lib = lib.to_str().unwrap();
    // TLC 1.8.0 on DieHard.tla with INVARIANT TypeOK: 97 states generated, 16 distinct, depth 8
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib, "--threads", "4"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
    assert_eq!(v["spec"], "DieHard");
    assert_eq!(v["state_bytes"], 8);

    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib, "--threads", "2", "--compact", "1024", "--slots", "4096"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
}

/// A bare file name is the library in the working directory, not one the loader's search
/// path finds
#[test]
fn bare_library_name_is_the_working_directorys() {
    let lib = build("diehard_bare", &[]);
    let name = lib.file_name().unwrap().to_str().unwrap();
    let (ok, v, stderr) = host_in(lib.parent().unwrap(), &["gen-cpu-bfs", "--lib", name, "--threads", "2"]);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
}

#[test]
fn c_model_violation_has_tlcs_trace() {
    let lib = build("diehard_notsolved", &["-DWS_NOT_SOLVED"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--threads", "4"]);
    assert!(!ok);
    // results/tlc/examples/diehard_diehard-w1.log, without TLC's source locations
    let tlc = "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\n\
State 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\n\
State 2: <FillBigJug>\n/\\ big = 5\n/\\ small = 0\n\n\
State 3: <BigToSmall>\n/\\ big = 2\n/\\ small = 3\n\n\
State 4: <EmptySmallJug>\n/\\ big = 2\n/\\ small = 0\n\n\
State 5: <BigToSmall>\n/\\ big = 0\n/\\ small = 2\n\n\
State 6: <FillBigJug>\n/\\ big = 5\n/\\ small = 2\n\n\
State 7: <BigToSmall>\n/\\ big = 4\n/\\ small = 3\n\n";
    assert!(stderr.starts_with(tlc), "{stderr}");
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "NotSolved"}));
    assert_eq!(v["trace"][6]["vars"], serde_json::json!({"big": 4, "small": 3}));
}

/// `--dfid` runs a model library as it runs the compiled-in DieHard
#[test]
fn c_model_runs_under_dfid() {
    let lib = build("diehard_drivers", &["-DWS_NOT_SOLVED"]);
    let lib = lib.to_str().unwrap();
    // the compiled-in DieHard checks NotSolved too, so both stop on the same violation
    let (ok, v, _) = host(&["gen-cpu-dfid", "--lib", lib, "--max-depth", "9"]);
    let (want_ok, want, _) = host(&["gen-cpu-dfid", "--model", "trace_diehard", "--max-depth", "9"]);
    assert!(!ok && !want_ok);
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "NotSolved"}));
    assert_eq!(v["violation"], want["violation"]);
    assert_eq!(v["trace"], want["trace"]);

    // without NotSolved, a depth past the diameter reaches all 16 states
    let plain = build("diehard", &[]);
    let (ok, v, stderr) = host(&["gen-cpu-dfid", "--lib", plain.to_str().unwrap(), "--max-depth", "9"]);
    assert!(ok, "{stderr}");
    assert_eq!((counts(&v).0, counts(&v).2), (16, 8));
    assert_eq!(v["dfid"]["complete"], true);
}

/// A model library's start sets two registers before its one initial state, whose invariant
/// reads the second. The second write's value reads the first, which the start sees as TLC
/// does, though the runner keeps the writes to do in Init's order. With x stepping to 2, where
/// Inv fails, the trace to it replays those writes before x = 0 and x = 1 are checked again
#[test]
fn startup_effects_run_before_the_first_check() {
    let lib = build_from("runtime_start.c", "runtime_start", &[]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--threads", "1"]);
    assert!(ok, "{v} {stderr}");
    assert_eq!(counts(&v), (1, 2, 1), "{v}");

    let deep = build_from("runtime_start.c", "runtime_start_two", &["-DWS_REACH_TWO"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", deep.to_str().unwrap(), "--threads", "1"]);
    assert!(!ok, "Inv fails at x = 2: {v}");
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "Inv"}), "{v} {stderr}");
    let xs: Vec<&Value> = v["trace"].as_array().unwrap_or_else(|| panic!("a trace: {v} {stderr}")).iter().map(|s| &s["vars"]["x"]).collect();
    assert_eq!(xs, [0, 1, 2], "{v}");
}

/// Version 11 numbers no effect by its place in Init's order, so a search that checks each
/// state as Init generates it has no order to follow. A simulation does all of Init before its
/// first check, so that one answers, and a depth-first search of a model that writes registers
/// is refused whatever the version
#[test]
fn an_older_runtime_library_answers_where_its_start_comes_first() {
    let old = build_from("runtime_start.c", "runtime_start_v11", &["-DABI_V11"]);
    let old = old.to_str().unwrap();
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", old, "--threads", "1"]);
    assert!(!ok && v["distinct"].is_null(), "{v}");
    assert!(stderr.contains("Init prints or writes registers, and a library of a model ABI version before 12"), "{stderr}");
    let new = build_from("runtime_start.c", "runtime_start_simulated", &[]);
    let new = new.to_str().unwrap();
    let walk = |lib: &str| {
        let (ok, mut v, stderr) = host(&["gen-cpu-simulate", "--lib", lib, "--threads", "1", "--num-traces", "5", "--depth", "4", "--seed", "3"]);
        assert!(ok, "{v} {stderr}");
        let mut walk = v["simulation"].take();
        assert!(walk.as_object_mut().unwrap().remove("states_per_s").is_some(), "{walk}");
        walk
    };
    assert_eq!(walk(old), walk(new));
    for lib in [old, new] {
        let (ok, v, stderr) = host(&["gen-cpu-dfid", "--lib", lib, "--max-depth", "3"]);
        assert!(!ok && v["distinct"].is_null(), "{v}");
        assert!(stderr.contains("writes TLC's registers"), "{stderr}");
    }
}

/// Filling the small jug raises TLC's error where the big one holds 4 gallons, the seventh
/// state of the shortest way there. Every search stops on it, names the action and prints the
/// behavior, whatever its threads and wherever it keeps its states
#[test]
fn an_error_in_next_prints_its_trace() {
    let lib = build("diehard_raises", &["-DWS_RAISE"]);
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("model_abi_raises");
    std::fs::create_dir_all(&dir).unwrap();
    let modes: [&[&str]; 4] = [
        &["--threads", "1"],
        &["--threads", "4"],
        &["--threads", "4", "--compact", "1024"],
        &["--threads", "4", "--compact", "16", "--spill", dir.to_str().unwrap(), "--spill-ram", "0"],
    ];
    let mut seen = None;
    for mode in modes {
        let (ok, v, stderr) = host(&[&["gen-cpu-bfs", "--lib", lib.to_str().unwrap()][..], mode].concat());
        assert!(!ok, "{mode:?}: {v}");
        assert!(stderr.contains("Error: Evaluating action FillSmallJug failed computing a successor of state 7.\nError: The behavior up to this point is:\n"), "{mode:?}: {stderr}");
        assert_eq!(v["violation"], serde_json::json!({"kind": "evaluation error", "name": "FillSmallJug", "raised": "module", "site": 0, "stage": "next"}), "{mode:?}: {v}");
        assert_eq!(v["trace"].as_array().map(Vec::len), Some(7), "{mode:?}: {v}");
        assert_eq!(v["trace"][6]["vars"]["big"], 4, "{mode:?}: {v}");
        let at = (v["stopped_bfs"].clone(), v["trace"].clone());
        assert!(at.0["generated"].as_u64() > at.0["distinct"].as_u64(), "{mode:?}: {v}");
        assert_eq!(*seen.get_or_insert_with(|| at.clone()), at, "{mode:?}");

        // without a trace the stop still names the failure's kind and TLC's totals there
        let (ok, v, _) = host(&[&["gen-cpu-bfs", "--no-trace", "--lib", lib.to_str().unwrap()][..], mode].concat());
        assert!(!ok && v["trace"].is_null(), "{mode:?}: {v}");
        assert_eq!(v["violation"]["raised"], "module", "{mode:?}: {v}");
        assert_eq!(v["stopped_bfs"], at.0, "{mode:?}: {v}");
    }
}

/// A checkpoint of a model library resumes under the same library, with TLC's counts or the
/// whole trace from Init, and is refused under another library
#[test]
fn c_model_checkpoints_resume_under_the_same_library() {
    let plain = build("diehard_ckpt", &[]);
    // the same model built another way is other bytes, so it may not resume the checkpoint
    let rebuilt = build("diehard_ckpt_o0", &["-O0"]);
    let solved = build("diehard_ckpt_notsolved", &["-DWS_NOT_SOLVED"]);
    let dir = |name: &str| {
        let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("model_abi_ckpt").join(name);
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.parent().unwrap()).unwrap();
        d
    };
    // a checkpoint at this depth pauses the run, as SIGINT would
    let pause = |lib: &Path, d: &Path| {
        let out = warpspec_host()
            .args(["gen-cpu-bfs", "--threads", "2", "--checkpoint-interval", "0", "--lib"])
            .arg(lib)
            .arg("--checkpoint")
            .arg(d)
            .env("TLAGPU_PAUSE_AT_DEPTH", "3")
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(3), "{}", String::from_utf8_lossy(&out.stderr));
    };
    let recover = |lib: &Path, d: &Path| host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--recover", d.to_str().unwrap()]);

    let d = dir("plain");
    pause(&plain, &d);
    let (ok, _, stderr) = recover(&rebuilt, &d);
    assert!(!ok && stderr.contains("the --lib library differs"), "another library must not resume it: {stderr}");
    let (ok, _, stderr) = recover(&solved, &d);
    assert!(!ok && stderr.contains("its invariants is"), "{stderr}");
    let (ok, v, stderr) = recover(&plain, &d);
    assert!(ok, "{stderr}");
    assert_eq!(counts(&v), (16, 97, 8));
    assert_eq!(v["init"].as_u64(), Some(1), "{v}");

    // a manifest without `totals.init` is corrupt, even with a checksum that matches it: the
    // seed count is never guessed
    let manifest_path = d.join("manifest.json");
    let mut manifest: Value = serde_json::from_slice(&std::fs::read(&manifest_path).unwrap()).unwrap();
    manifest["totals"].as_object_mut().unwrap().remove("init");
    manifest.as_object_mut().unwrap().remove("checksum");
    fn canonical(v: &Value) -> String {
        match v {
            Value::Object(o) => {
                let mut keys: Vec<&String> = o.keys().collect();
                keys.sort();
                let fields: Vec<String> = keys.iter().map(|k| format!("{}:{}", Value::String((*k).clone()), canonical(&o[k.as_str()]))).collect();
                format!("{{{}}}", fields.join(","))
            }
            Value::Array(a) => format!("[{}]", a.iter().map(canonical).collect::<Vec<_>>().join(",")),
            v => v.to_string(),
        }
    }
    let sum = canonical(&manifest).as_bytes().iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3));
    manifest["checksum"] = Value::String(format!("{sum:016x}"));
    std::fs::write(&manifest_path, serde_json::to_vec_pretty(&manifest).unwrap()).unwrap();
    let (ok, _, stderr) = recover(&plain, &d);
    assert!(!ok && stderr.contains("manifest.json is corrupt: a field is missing or malformed"), "{stderr}");

    let d = dir("notsolved");
    pause(&solved, &d);
    let (ok, v, stderr) = recover(&solved, &d);
    assert!(!ok);
    assert!(stderr.starts_with("Error: Invariant NotSolved is violated."), "{stderr}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(7), "the trace starts at Init: {v}");
    assert_eq!(v["trace"][6]["vars"], serde_json::json!({"big": 4, "small": 3}));
}

/// `gen-cpu-simulate` walks a model library's behaviors as it walks the compiled-in DieHard's
#[test]
fn c_model_simulates_like_the_compiled_model() {
    let lib = build("diehard_sim", &["-DWS_NOT_SOLVED"]);
    let sim = ["--num-traces", "500", "--depth", "30", "--seed", "7", "--threads", "1"];
    let (ok, v, _) = host(&[&["gen-cpu-simulate", "--lib", lib.to_str().unwrap()][..], &sim].concat());
    let (want_ok, want, _) = host(&[&["gen-cpu-simulate", "--model", "trace_diehard"][..], &sim].concat());
    assert!(!ok && !want_ok, "the jugs reach 4 gallons");
    assert_eq!(v["violation"], serde_json::json!({"kind": "invariant", "name": "NotSolved"}));
    assert_eq!(v["trace"], want["trace"]);
}

#[test]
fn model_libraries_are_checked() {
    let lib = build("diehard_checked", &[]);
    let (ok, _, stderr) = host(&["gen-cpu-bfs", "--lib", fixtures().join("diehard.c").to_str().unwrap()]);
    assert!(!ok);
    assert!(stderr.contains("load model library"), "{stderr}");

    let (ok, _, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap(), "--model", "trace_diehard"]);
    assert!(!ok);
    assert!(stderr.contains("cannot be used with"), "{stderr}");
}

/// A model under a VIEW whose tableau reads each successor Next generates
/// (tests/fixtures/view_live.c, specs/regress/ViewAbi.tla). Its liveness PROPERTY holds, as
/// TLC finds (2 states generated, 1 distinct, depth 1), where the library lists the atoms the
/// tableau reads and evaluates them alone (version 11). A version 10 library lists none, so
/// its temporal checks under the VIEW are refused rather than read off the view's state,
/// where the PROPERTY would fail; its liveness without a VIEW still runs
#[test]
fn view_liveness_needs_the_tableau_atoms_of_version_11() {
    let v11 = build_from("view_live.c", "view_live_v11", &[]);
    for (extra, status) in [(&[][..], serde_json::json!("ok")), (&["--skip-liveness"][..], Value::Null)] {
        let (ok, v, stderr) = host(&[&["gen-cpu-bfs", "--lib", v11.to_str().unwrap(), "--threads", "1"][..], extra].concat());
        assert!(ok, "{stderr}");
        assert_eq!(v["status"], status, "{v}");
        assert_eq!(counts(&v), (1, 2, 1), "{v}");
    }

    // version 11 with tableau atoms under a VIEW needs the callback that evaluates them alone
    let bare = build_from("view_live.c", "view_live_v11_bare", &["-DNO_TABLEAU_FN"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", bare.to_str().unwrap(), "--threads", "1"]);
    assert!(!ok, "{v}");
    assert!(stderr.contains("no live_tableau callback"), "{stderr}");

    let v10 = build_from("view_live.c", "view_live_v10", &["-DABI_V10"]);
    let v10 = v10.to_str().unwrap();
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", v10, "--threads", "1"]);
    assert!(!ok, "{v}");
    assert!(stderr.contains("ABI version 11"), "{stderr}");

    // TLC on ViewAbiPlain.cfg: 2 states generated, 2 distinct, depth 2
    let plain = build_from("view_live.c", "view_live_v10_plain", &["-DABI_V10", "-DNO_VIEW"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", plain.to_str().unwrap(), "--threads", "1"]);
    assert!(ok, "{stderr}");
    assert_eq!(v["status"], "ok", "{v}");
    assert_eq!(counts(&v), (2, 2, 2), "{v}");
}

/// The releases that read model libraries, each with the version its header defines
const RELEASES: [(&str, u32); 3] = [("v0.2.1", 6), ("v0.3.2", 15), ("v0.4.0", 17)];

/// The builds of `ring.c` every release's header compiles, by what they make the model do
const RINGS: [(&str, &[&str]); 15] = [
    ("plain", &[]),
    ("violation", &["-DBELOW"]),
    ("error", &["-DRAISES"]),
    ("pruned_checked", &["-DBELOW", "-DPRUNES", "-DCHECKS"]),
    ("pruned_unchecked", &["-DBELOW", "-DPRUNES"]),
    ("pruned_nothing_to_check", &["-DPRUNES"]),
    ("one_name_violation", &["-DBELOW", "-DONE_NAME"]),
    ("one_name_error", &["-DRAISES", "-DONE_NAME"]),
    ("one_name_pruned_checked", &["-DBELOW", "-DPRUNES", "-DCHECKS", "-DONE_NAME"]),
    ("prints", &["-DRUNTIME"]),
    ("prints_violation", &["-DBELOW", "-DRUNTIME"]),
    ("prints_pruned_checked", &["-DBELOW", "-DPRUNES", "-DCHECKS", "-DRUNTIME"]),
    ("stutters", &["-DEVENTUALLY"]),
    ("returns", &["-DEVENTUALLY", "-DFAIR"]),
    ("prints_stutters", &["-DEVENTUALLY", "-DRUNTIME"]),
];

/// The builds only a header of version 9 and later compiles
const LATER_RINGS: [(&str, &[&str]); 4] = [
    ("batch", &["-DBELOW", "-DPRUNES", "-DCHECKS", "-DBATCH"]),
    ("batch_error", &["-DRAISES", "-DBATCH"]),
    ("arena", &["-DBELOW", "-DARENA"]),
    ("arena_error", &["-DRAISES", "-DARENA"]),
];

const RING_RUNS: [(&str, &[&str]); 5] = [
    ("bfs", &["gen-cpu-bfs", "--threads", "1"]),
    ("bfs_untraced", &["gen-cpu-bfs", "--threads", "1", "--no-trace"]),
    ("compact", &["gen-cpu-bfs", "--threads", "1", "--compact", "1024"]),
    ("dfid", &["gen-cpu-dfid", "--max-depth", "9"]),
    ("simulate", &["gen-cpu-simulate", "--threads", "1", "--num-traces", "50", "--depth", "9", "--seed", "3"]),
];

/// What `runner` answers about the model in `lib`: its exit, what it printed and the parts of
/// its report that are about the model
fn answer(runner: &Path, lib: &Path, run: &[&str]) -> Value {
    let out = Command::new(runner).args(run).arg("--lib").arg(lib).env_remove("RUST_BACKTRACE").output().expect("run a runner");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut lines: Vec<&str> = stdout.lines().collect();
    let report: Value = lines.last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or(Value::Null);
    if !report.is_null() {
        lines.pop();
    }
    let told = ["distinct", "generated_all", "depth", "status", "violation", "trace", "stopped_bfs", "lasso"];
    // where in its source a runner raised a stop, and how it colors one, are its own
    let stderr = String::from_utf8_lossy(&out.stderr);
    let told_error = stderr.split("\nLocation:\n").next().unwrap_or_default();
    let plain: String = told_error.split('\x1b').enumerate().map(|(i, part)| if i == 0 { part } else { part.split_once('m').map_or("", |(_, text)| text) }).collect();
    serde_json::json!({
        "exit": out.status.code(),
        "printed": lines,
        "report": told.iter().filter(|k| !report[**k].is_null()).map(|k| ((*k).to_owned(), report[*k].clone())).collect::<serde_json::Map<_, _>>(),
        "stderr": plain.lines().collect::<Vec<_>>(),
    })
}

/// How a run of a released library answers now, beside how v0.4.0's runner answered it
enum Now {
    /// The same way
    Same,
    /// With no verdict as the library leaves out the fact this names, after the search printed
    /// these, and with the advice to check the spec itself
    Withheld(&'static str, &'static [&'static str]),
    /// With the refusal any library gets, which contains this
    Refused(&'static str),
    /// As v0.4.0 answered another run of the library
    As(&'static str),
    /// With the counterexample TLC gives to `Returns` under `-workers 1 -fp 0`, where v0.4.0
    /// stuttered from x = 1
    TlcCycle,
}

const TLC_CYCLE: &str = "Error: Temporal property Returns was violated.\n\n\
Error: The following behavior constitutes a counter-example:\n\n\
State 1: <Initial predicate>\nx = 0\n\n\
State 2: <Step>\nx = 1\n\n\
State 3: <Jump>\nx = 3\n\n\
State 4: <Jump>\nx = 5\n\n\
State 5: Stuttering";

/// What `ring.c` prints up to the violation of Below, breadth first and depth first
const PRINTED: &[&str] = &["print: \"start\"", "print: 1", "print: 2", "print: 3"];
const PRINTED_DEEPENING: &[&str] = &["print: \"start\"", "print: 1", "print: 1", "print: 2", "print: 3"];

/// Each answer that is not v0.4.0's. It answered past what the library says, printed less than
/// TLC or refused what this runner checks
fn now(release: &str, ring: &str, run: &str) -> Now {
    match (ring, run) {
        ("pruned_unchecked", _) => Now::Withheld("does not say that it checks them", &[]),
        ("arena_error", _) => Now::Withheld("arena", &[]),
        ("prints_violation" | "prints_pruned_checked", "bfs" | "bfs_untraced" | "compact") | ("prints_stutters", "bfs" | "bfs_untraced") if release == "v0.2.1" => {
            Now::Withheld("does not say between which of the initial states", &[])
        }
        // TLC prints "start", 1 and 3 once more as it rebuilds the trace, which v0.4.0 left out
        ("prints_violation" | "prints_pruned_checked", "bfs" | "bfs_untraced" | "compact") => Now::Withheld("does not say what that prints", PRINTED),
        ("prints" | "prints_violation" | "prints_pruned_checked", "dfid") if release == "v0.2.1" => Now::Refused("writes TLC's registers"),
        // TLC generates the whole of each action before it checks a state, so it prints in
        // another order than the library's one pass over them, which v0.4.0 kept
        ("prints_violation" | "prints_pruned_checked", "dfid") => Now::Withheld("cannot reproduce prints in TLC's action order", PRINTED_DEEPENING),
        ("prints", "compact") => Now::As("bfs"),
        ("prints_stutters", "compact") => Now::Refused("--compact needs --skip-liveness"),
        ("stutters" | "prints_stutters", "bfs" | "bfs_untraced" | "simulate") => Now::TlcCycle,
        _ => Now::Same,
    }
}

/// Whether `got` has no verdict, for the reason that contains `why`, after the search printed
/// `printed`, and tells to check the spec itself only where that gives the answer, as `advised`
fn stopped(got: &Value, why: &str, printed: &[&str], advised: bool) -> bool {
    let stderr = got["stderr"].to_string();
    got["exit"] == 1
        && got["printed"] == serde_json::json!(printed)
        && got["report"] == serde_json::json!({})
        && stderr.contains(why)
        && stderr.contains("Check the spec itself with this version of WarpSpec") == advised
}

/// A library built against the header of each release answers as v0.4.0's runner answered it,
/// prints and counterexamples included, except as [`now`] lists.
/// `MODEL_ABI_V040=<runner>` rewrites the answers with those of a v0.4.0 runner built with the
/// `dynamic` feature
#[test]
fn released_libraries_answer_as_their_runner_answered() {
    let recorded = fixtures().join("released/answers.json");
    let oracle = std::env::var_os("MODEL_ABI_V040").map(PathBuf::from);
    let runner = oracle.clone().unwrap_or_else(|| env!("CARGO_BIN_EXE_warpspec-host").into());
    let mut answers = serde_json::Map::new();
    for (release, version) in RELEASES {
        let later = LATER_RINGS.iter().filter(|_| version >= 9);
        for (ring, defines) in RINGS.iter().chain(later) {
            let lib = build_against(&format!("released/{release}"), "ring.c", &format!("ring_{release}_{ring}"), defines);
            for (run, args) in RING_RUNS {
                answers.insert(format!("{release} {ring} {run}"), answer(&runner, &lib, args));
            }
        }
    }
    if oracle.is_some() {
        std::fs::write(&recorded, serde_json::to_string_pretty(&answers).unwrap() + "\n").unwrap();
        return;
    }
    let want: serde_json::Map<String, Value> = serde_json::from_slice(&std::fs::read(&recorded).unwrap()).unwrap();
    assert!(answers.keys().eq(want.keys()), "the recorded answers are for other builds or runs");
    let mut wrong = Vec::new();
    for (at, got) in &answers {
        let [release, ring, run] = at.split(' ').collect::<Vec<_>>()[..] else { unreachable!("{at}") };
        let right = match now(release, ring, run) {
            Now::Same => *got == want[at],
            Now::Withheld(why, printed) => stopped(got, why, printed, true),
            Now::Refused(why) => stopped(got, why, &[], false),
            Now::As(other) => *got == want[&format!("{release} {ring} {other}")],
            Now::TlcCycle => {
                let mut tlc = want[at].clone();
                assert_eq!(tlc["report"]["lasso"], serde_json::json!({"stem": 1, "cycle": 1}), "{at}");
                tlc["report"]["lasso"] = serde_json::json!({"stem": 3, "cycle": 1});
                if tlc["stderr"] != serde_json::json!([]) {
                    tlc["stderr"] = TLC_CYCLE.lines().collect::<Vec<_>>().into();
                }
                *got == tlc
            }
        };
        if !right {
            wrong.push(format!("{at}\n  v0.4.0: {}\n  now:    {got}", want[at]));
        }
    }
    assert!(wrong.is_empty(), "{} of {} answers differ\n{}", wrong.len(), answers.len(), wrong.join("\n"));
}

#[test]
fn a_version_no_release_had_is_refused() {
    for version in [0, 18, 20, 21, 23] {
        let lib = build_from("ring.c", &format!("ring_{version}"), &[&format!("-DVERSION={version}")]);
        let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", lib.to_str().unwrap()]);
        assert!(!ok && v["distinct"].is_null(), "{v}");
        let want = format!("built for model ABI version {version}, this runner reads versions 1 to 17 and 22");
        assert!(stderr.contains(&want), "{stderr}");
    }
}
