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
    let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("model_abi").join(format!("{name}.{}", std::env::consts::DLL_EXTENSION));
    std::fs::create_dir_all(out.parent().unwrap()).unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
    let mut cmd = Command::new(&cc);
    cmd.args(["-std=c99", "-O2", "-shared", "-fPIC", "-I"]).arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("include")).args(defines).arg(fixtures().join(source)).arg("-o").arg(&out);
    let res = cmd.output().unwrap_or_else(|e| panic!("run {cc}: {e}"));
    assert!(res.status.success(), "{cc} failed: {}", String::from_utf8_lossy(&res.stderr));
    out
}

fn host(args: &[&str]) -> (bool, Value, String) {
    host_in(Path::new("."), args)
}

/// `warpspec-host` with `args`, run in `dir`
fn host_in(dir: &Path, args: &[&str]) -> (bool, Value, String) {
    let out = warpspec_host().args(args).current_dir(dir).output().expect("run warpspec-host");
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

/// A library built before the ordered walk cannot say which failure TLC meets first, so the
/// breadth-first search refuses it with no answer rather than find one it cannot place
#[test]
fn a_library_without_the_ordered_walk_is_refused() {
    let old = build("diehard_before_ordered", &["-DWS_BEFORE_ORDERED"]);
    let (ok, v, stderr) = host(&["gen-cpu-bfs", "--lib", old.to_str().unwrap(), "--threads", "1"]);
    assert!(!ok, "{v}");
    assert!(stderr.contains("model ABI version 21"), "{stderr}");
    assert!(v["distinct"].is_null() && v["violation"].is_null(), "{v}");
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
