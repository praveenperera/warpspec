//! Pause and resume (`--checkpoint`, `--recover`): a search paused at a level boundary and
//! recovered, under the plain table, the compact set or the spill tier and across them, must
//! end with TLC's counts and verdicts; a recovered run that fails must print the full trace
//! from Init; and `--recover` must refuse another model's checkpoint or a damaged one

#[path = "support/runner.rs"]
mod runner;

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::Duration;

use runner::warpspec_host;
use serde_json::Value;

/// A checkpoint at this depth or deeper pauses the run, as SIGINT would
const PAUSE_AT: &str = "TLAGPU_PAUSE_AT_DEPTH";

fn host(args: &[&str], pause_at: Option<u64>) -> Output {
    let mut cmd = warpspec_host();
    cmd.args(args).env_remove(PAUSE_AT);
    if let Some(d) = pause_at {
        cmd.env(PAUSE_AT, d.to_string());
    }
    cmd.output().expect("run warpspec-host")
}

fn json(o: &Output) -> Value {
    let out = String::from_utf8_lossy(&o.stdout);
    out.lines().last().and_then(|l| serde_json::from_str(l).ok()).unwrap_or_else(|| panic!("no JSON on stdout: {out}\nstderr: {}", String::from_utf8_lossy(&o.stderr)))
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// The number after `"key": ` in a pretty-printed manifest
fn json_u64(text: &str, key: &str) -> u64 {
    let at = text.find(&format!("\"{key}\": ")).unwrap() + key.len() + 4;
    text[at..].split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()
}

fn counts(v: &Value) -> (u64, u64, u64) {
    (v["distinct"].as_u64().unwrap(), v["generated_all"].as_u64().unwrap(), v["depth"].as_u64().unwrap())
}

/// An empty directory for one test case
fn fresh(name: &str) -> PathBuf {
    let d = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("checkpoint").join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(d.parent().unwrap()).unwrap();
    d
}

fn s(p: &Path) -> &str {
    p.to_str().unwrap()
}

/// The files a checkpoint directory holds, sorted
fn listing(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
    v.sort();
    v
}

/// How a run keeps its visited set: the plain table, the compact set, or the spill tier with
/// everything in files, as `tests/spill.rs` forces it
#[derive(Clone, Copy, Debug)]
enum Mode {
    Plain,
    Compact,
    Spill,
}

fn mode_args(m: Mode, spill: &Path) -> Vec<String> {
    match m {
        Mode::Plain => vec![],
        Mode::Compact => vec!["--compact".into(), "262144".into()],
        Mode::Spill => ["--compact", "16", "--slots", "64", "--spill", s(spill), "--spill-ram", "0"].map(String::from).to_vec(),
    }
}

fn run(model: &str, m: Mode, extra: &[&str], pause_at: Option<u64>) -> Output {
    let spill = fresh(&format!("spill-{model}-{m:?}"));
    let margs = mode_args(m, &spill);
    let mut args = vec!["gen-cpu-bfs", "--model", model, "--threads", "4", "--skip-liveness"];
    args.extend(margs.iter().map(String::as_str));
    args.extend_from_slice(extra);
    host(&args, pause_at)
}

/// Pauses `model` at `at` under `save`, checking the paused report and the directory, and
/// returns the directory
fn pause(model: &str, save: Mode, at: u64, name: &str) -> PathBuf {
    pause_under(model, save, &[], at, name).0
}

/// [`pause`] with more `flags`, returning the paused report beside the directory
fn pause_under(model: &str, save: Mode, flags: &[&str], at: u64, name: &str) -> (PathBuf, Value) {
    let dir = fresh(name);
    let o = run(model, save, &[flags, &["--checkpoint", s(&dir), "--checkpoint-interval", "0"]].concat(), Some(at));
    assert_eq!(o.status.code(), Some(3), "{model} {save:?} should pause: {}", stderr(&o));
    let v = json(&o);
    assert_eq!(v["status"], "paused");
    assert_eq!(v["depth"].as_u64(), Some(at), "{model} {save:?}");
    // every level's end up to the pause saved once, and each save replaced the one before
    assert_eq!(v["checkpoint"]["saves"].as_u64(), Some(at), "{v}");
    assert_eq!(v["checkpoint"]["depth"].as_u64(), Some(at));
    assert_eq!(listing(&dir), [format!("ckpt-{}", at - 1), "lock".into(), "manifest.json".into()], "{model} {save:?}");
    (dir, v)
}

/// German's protocol under SYMMETRY, in the counts the CPU gencheck gate holds it to
const GERMAN: (u64, u64, u64) = (1107, 3281, 19);

#[test]
fn recovered_runs_keep_tlc_counts_in_every_mode() {
    let modes = [Mode::Plain, Mode::Compact, Mode::Spill];
    let whole = run("german_cmp", Mode::Plain, &[], None);
    assert!(whole.status.success(), "{}", stderr(&whole));
    assert_eq!(counts(&json(&whole)), GERMAN, "uninterrupted");
    for save in modes {
        for resume in modes {
            let dir = pause("german_cmp", save, 9, &format!("german-{save:?}-{resume:?}"));
            let o = run("german_cmp", resume, &["--recover", s(&dir)], None);
            assert!(o.status.success(), "{save:?} -> {resume:?}: {}", stderr(&o));
            let v = json(&o);
            assert_eq!(counts(&v), GERMAN, "saved {save:?}, resumed {resume:?}");
            assert_eq!(v["checkpoint"]["recovered_depth"].as_u64(), Some(9));
            assert!(v.get("status").is_none(), "{v}");
        }
    }
}

/// A model large enough to be stopped as it searches, in the counts the same gate holds it to
const LARGE: (u64, u64, u64) = (1_321_761, 16_959_159, 28);

/// Pauses `model` at `at`, saving there alone, under `flags`
fn pause_once(model: &str, flags: &[&str], at: u64, name: &str) -> (PathBuf, Value) {
    let dir = fresh(name);
    let o = run(model, Mode::Plain, &[flags, &["--checkpoint", s(&dir)]].concat(), Some(at));
    assert_eq!(o.status.code(), Some(3), "{name}: {}", stderr(&o));
    let v = json(&o);
    assert_eq!((v["status"].as_str(), v["depth"].as_u64()), (Some("paused"), Some(at)), "{name}: {v}");
    assert_eq!(v["checkpoint"]["saves"].as_u64(), Some(1), "{name}: {v}");
    assert_eq!(listing(&dir), ["ckpt-0", "lock", "manifest.json"], "{name}");
    (dir, v)
}

#[test]
fn a_checkpoint_past_the_memory_budget_resumes_in_memory_and_in_files() {
    let sp = fresh("spill-dir");
    std::fs::create_dir_all(&sp).unwrap();
    let budget = ["--auto-ram", "4K", "--auto-spill-dir", s(&sp)];
    let (dir, v) = pause_once("german_cmp", &budget, 14, "budget");
    assert_eq!(v["checkpoint"]["mode"], "spill", "{v}");
    assert_eq!(v["extra"]["index"]["kind"], "spill", "{v}");
    for (extra, mode) in [(&budget[..], "spill"), (&[], "plain"), (&["--slots", "1107"], "plain")] {
        // a resumed run saves only where it pauses or its interval passes, so each one here
        // starts from the same checkpoint
        let o = run("german_cmp", Mode::Plain, &[extra, &["--recover", s(&dir)]].concat(), None);
        assert!(o.status.success(), "{extra:?}: {}", stderr(&o));
        let v = json(&o);
        assert_eq!(counts(&v), GERMAN, "{extra:?}");
        assert_eq!(v["checkpoint"]["mode"], mode, "{extra:?}: {v}");
        assert_eq!(v["checkpoint"]["recovered_depth"].as_u64(), Some(14), "{extra:?}");
    }
    // each run's spill directory goes when it ends
    assert_eq!(std::fs::read_dir(&sp).unwrap().count(), 0, "files left in {}", sp.display());
}

/// The Lamport mutex of `results/tlc/lm-c6-w24.log`
const LM: (u64, u64, u64) = (724_274, 2_729_079, 61);

/// Resumes the `LM` checkpoint in `dir` under `flags`, to TLC's counts, in `mode`
fn resume_lm(flags: &[&str], dir: &Path, mode: &str) {
    let o = run("lm_c6", Mode::Plain, &[flags, &["--recover", s(dir)]].concat(), None);
    assert!(o.status.success(), "{flags:?}: {}", stderr(&o));
    let v = json(&o);
    assert_eq!(counts(&v), LM, "{flags:?}");
    assert_eq!(v["checkpoint"]["mode"], mode, "{flags:?}: {v}");
}

#[test]
fn an_auto_sized_table_grows_and_resumes_at_the_size_it_holds() {
    let (dir, v) = pause_under("lm_c6", Mode::Plain, &["--no-dense-bitmap"], 30, "auto-grow");
    assert_eq!(v["checkpoint"]["mode"], "plain", "{v}");
    let held = v["distinct"].as_u64().unwrap();
    assert!(held > 4096 && held < LM.0, "{v}");
    resume_lm(&["--no-dense-bitmap"], &dir, "plain");
}

#[test]
fn an_auto_sized_table_checkpoints_on_past_its_spill_point() {
    let sp = fresh("auto-spill-dir");
    std::fs::create_dir_all(&sp).unwrap();
    let budget = ["--no-dense-bitmap", "--auto-ram", "2M", "--auto-spill-dir", s(&sp)];
    // the search moves to files partway through and goes on saving every level from there, and
    // its checkpoint resumes in files under the same budget and in memory without one
    for (name, extra, mode) in
        [("auto-spill-same", &budget[..], "spill"), ("auto-spill-plain", &[], "plain"), ("auto-spill-fixed", &["--slots", "2097152"], "plain")]
    {
        let (dir, v) = pause_under("lm_c6", Mode::Plain, &budget, 40, name);
        assert_eq!(v["checkpoint"]["mode"], "spill", "{v}");
        assert_eq!(v["extra"]["index"]["kind"], "spill", "{v}");
        resume_lm(extra, &dir, mode);
    }
    // each run's spill directory goes when it ends
    assert_eq!(std::fs::read_dir(&sp).unwrap().count(), 0, "files left in {}", sp.display());
}

#[test]
fn a_full_table_whose_keys_went_into_the_hot_tier_checkpoints_and_resumes() {
    let sp = fresh("auto-hot-spill-dir");
    std::fs::create_dir_all(&sp).unwrap();
    // the table fills with the budget free, so its keys go into memory and each save flushes
    // them into the saved runs
    let flags = ["--compact", "16", "--spill", s(&sp), "--spill-ram", "1G"];
    let (dir, v) = pause_under("lm_c6", Mode::Plain, &flags, 40, "auto-hot");
    assert_eq!(v["checkpoint"]["mode"], "spill", "{v}");
    resume_lm(&flags, &dir, "spill");
    assert_eq!(std::fs::read_dir(&sp).unwrap().count(), 0, "files left in {}", sp.display());
}

#[test]
fn a_violation_past_the_spill_point_after_recovery_prints_the_whole_trace() {
    // trace_hanoi fails its invariant deep in the search, which a 256-byte budget spills early
    let sp = fresh("auto-violation-spill");
    std::fs::create_dir_all(&sp).unwrap();
    let budget = ["--auto-ram", "256", "--auto-spill-dir", s(&sp)];
    let whole = run("trace_hanoi", Mode::Plain, &["--slots", "1048576"], None);
    assert!(!whole.status.success());
    let (dir, v) = pause_once("trace_hanoi", &budget, 8, "auto-violation");
    assert_eq!(v["checkpoint"]["mode"], "spill");
    let o = run("trace_hanoi", Mode::Plain, &[&budget[..], &["--recover", s(&dir)]].concat(), None);
    assert_eq!(o.status.code(), whole.status.code(), "{}", stderr(&o));
    assert_eq!(json(&o)["trace"], json(&whole)["trace"]);
    assert!(json(&o)["trace"].as_array().is_some_and(|t| t.len() > 4), "{}", stderr(&o));
}

#[test]
fn a_run_pauses_and_resumes_more_than_once() {
    let dir = pause("german_cmp", Mode::Spill, 5, "twice");
    // the second leg checkpoints into the directory it resumed from, after the first's seq
    let o = run("german_cmp", Mode::Compact, &["--recover", s(&dir), "--checkpoint-interval", "0"], Some(13));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    let v = json(&o);
    assert_eq!((v["depth"].as_u64(), v["checkpoint"]["saves"].as_u64()), (Some(13), Some(8)), "{v}");
    assert_eq!(listing(&dir), ["ckpt-12", "lock", "manifest.json"]);
    let o = run("german_cmp", Mode::Plain, &["--recover", s(&dir)], None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), GERMAN);
}

#[test]
fn a_violation_after_recovery_prints_the_whole_trace() {
    // trace_diehard fails NotSolved at depth 6, and trace_deadlock deadlocks expanding depth
    // 2, both after the checkpoint at depth 2
    for (model, want) in [("trace_diehard", "Error: Invariant NotSolved is violated."), ("trace_deadlock", "Error: Deadlock reached.")] {
        for m in [Mode::Plain, Mode::Spill] {
            let whole = run(model, m, &[], None);
            assert!(!whole.status.success());
            let dir = pause(model, m, 2, &format!("{model}-{m:?}"));
            let o = run(model, m, &["--recover", s(&dir)], None);
            assert_eq!(o.status.code(), whole.status.code(), "{model} {m:?}");
            let (err, whole_err) = (stderr(&o), stderr(&whole));
            assert!(err.contains(want) && err.contains("State 1: <Initial predicate>"), "{model} {m:?}: {err}");
            let text = |e: &str| e.lines().take_while(|l| !l.contains("checker error")).collect::<Vec<_>>().join("\n");
            assert_eq!(text(&err), text(&whole_err), "{model} {m:?}: the trace differs from the uninterrupted run's");
            let (t, w) = (json(&o)["trace"].clone(), json(&whole)["trace"].clone());
            // Init, through the checkpoint's level, to the failure
            assert!(t.as_array().is_some_and(|a| a.len() >= 3 && a[0]["action"] == "Initial predicate"), "{model}: {t}");
            assert_eq!(t, w, "{model} {m:?}");
        }
    }
}

#[test]
fn a_checkpoint_keyed_on_128_bits_resumes_only_under_fp128() {
    // saved and resumed under --fp128, in a fixed table and one that grows, the run ends with
    // TLC's counts
    for (name, sizing) in [("fp128-fixed", &["--slots", "2097152"][..]), ("fp128-grown", &[])] {
        let wide = [sizing, &["--fp128"]].concat();
        let (dir, _) = pause_once("german_cmp", &wide, 9, name);
        let manifest = std::fs::read_to_string(dir.join("manifest.json")).unwrap();
        assert_eq!(json_u64(&manifest, "fingerprint_bits"), 128, "{name}");
        // keyed on 64 bits, the resumed run could merge states the saved one keeps apart
        let o = run("german_cmp", Mode::Plain, &[sizing, &["--recover", s(&dir)]].concat(), None);
        assert_eq!(o.status.code(), Some(1), "{name}");
        assert!(stderr(&o).contains("the checkpoint keys its visited set on 128-bit fingerprints and this run on 64; resume with --fp128"), "{name}: {}", stderr(&o));
        let o = run("german_cmp", Mode::Plain, &[&wide[..], &["--recover", s(&dir)]].concat(), None);
        assert!(o.status.success(), "{name}: {}", stderr(&o));
        let v = json(&o);
        assert_eq!(counts(&v), GERMAN, "{name}");
        assert_eq!(v["checkpoint"]["recovered_depth"].as_u64(), Some(9), "{name}");
    }

    // a 64-bit checkpoint names no width and refuses a --fp128 resume
    let dir = pause("german_cmp", Mode::Plain, 9, "fp64");
    assert!(!std::fs::read_to_string(dir.join("manifest.json")).unwrap().contains("fingerprint_bits"));
    let o = run("german_cmp", Mode::Plain, &["--fp128", "--recover", s(&dir)], None);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("the checkpoint keys its visited set on 64-bit fingerprints and this run on 128; resume without --fp128"), "{}", stderr(&o));
    // nor can a --fp128 run resume in the compact set, which holds 64-bit keys
    let o = run("german_cmp", Mode::Compact, &["--fp128", "--recover", s(&dir)], None);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("--fp128 keys the visited set on 128-bit fingerprints, which the compact set (--compact) cannot hold"), "{}", stderr(&o));

    // a violation after the checkpoint prints the uninterrupted run's trace
    let whole = run("trace_diehard", Mode::Plain, &["--fp128"], None);
    assert_eq!(whole.status.code(), Some(1), "{}", stderr(&whole));
    let dir = fresh("fp128-trace");
    let o = run("trace_diehard", Mode::Plain, &["--fp128", "--checkpoint", s(&dir), "--checkpoint-interval", "0"], Some(2));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    let o = run("trace_diehard", Mode::Plain, &["--fp128", "--recover", s(&dir)], None);
    assert_eq!(o.status.code(), Some(1), "{}", stderr(&o));
    assert!(stderr(&o).contains("Error: Invariant NotSolved is violated."), "{}", stderr(&o));
    let (t, w) = (json(&o)["trace"].clone(), json(&whole)["trace"].clone());
    assert!(t.as_array().is_some_and(|a| a.len() >= 3 && a[0]["action"] == "Initial predicate"), "{t}");
    assert_eq!(t, w);
}

#[test]
fn recover_refuses_other_models_and_damaged_checkpoints() {
    let refuse = |args: &[&str], want: &str| {
        let o = host(args, None);
        assert!(!o.status.success(), "{args:?} should fail");
        assert!(stderr(&o).contains(want), "{args:?}: wanted {want:?} in {}", stderr(&o));
    };
    let dir = pause("german_cmp", Mode::Plain, 5, "damaged");
    let d = s(&dir);
    let base = ["gen-cpu-bfs", "--model", "german_cmp", "--threads", "4", "--skip-liveness", "--recover", d];
    refuse(&["gen-cpu-bfs", "--model", "lm_c6", "--skip-liveness", "--recover", d], "the checkpoint is of a different model");
    refuse(&["gen-cpu-bfs", "--model", "ewd998big_n4", "--skip-liveness", "--recover", d], "the checkpoint is of a different model");
    // a fresh run must not overwrite a checkpoint it did not resume
    refuse(&["gen-cpu-bfs", "--model", "german_cmp", "--skip-liveness", "--checkpoint", d], "holds a checkpoint already; resume it with --recover");
    refuse(&["gen-cpu-bfs", "--model", "german_cmp", "--skip-liveness", "--checkpoint-interval", "5"], "--checkpoint-interval spaces the checkpoints");
    refuse(&["gen-cpu-bfs", "--model", "live_weak", "--checkpoint", s(&fresh("live"))], "--checkpoint and --recover need --skip-liveness");
    refuse(&["gen-cpu-bfs", "--model", "german_cmp", "--skip-liveness", "--recover", s(&fresh("empty"))], "no checkpoint here (manifest.json is missing)");

    let data = dir.join("ckpt-4");
    let frontier = data.join("frontier.bin");
    let visited = data.join("visited.bin");
    let lineage = data.join("lineage.bin");
    let manifest = dir.join("manifest.json");
    let (keep_f, keep_v, keep_l, keep_m) = (
        std::fs::read(&frontier).unwrap(),
        std::fs::read(&visited).unwrap(),
        std::fs::read(&lineage).unwrap(),
        std::fs::read(&manifest).unwrap(),
    );

    // a flipped byte keeps the size, so only the checksum sees it
    for (path, keep) in [(&visited, &keep_v), (&lineage, &keep_l)] {
        let mut bad = keep.clone();
        bad[keep.len() / 2] ^= 0x40;
        std::fs::write(path, &bad).unwrap();
        refuse(&base, "is corrupt: its contents differ from what the checkpoint saved");
        std::fs::write(path, keep).unwrap();
    }

    std::fs::write(&frontier, &keep_f[..keep_f.len() - 8]).unwrap();
    refuse(&base, "is truncated or corrupt");
    std::fs::write(&frontier, &keep_f).unwrap();

    std::fs::write(&manifest, &keep_m[..keep_m.len() / 2]).unwrap();
    refuse(&base, "manifest.json is corrupt or truncated");
    let v1 = String::from_utf8(keep_m.clone()).unwrap().replace("\"version\": 2", "\"version\": 1");
    std::fs::write(&manifest, v1).unwrap();
    refuse(&base, "checkpoint format version 1 is not this build's 2");
    let other = String::from_utf8(keep_m.clone()).unwrap().replace("\"version\": 2", "\"version\": 99");
    std::fs::write(&manifest, other).unwrap();
    refuse(&base, "checkpoint format version 99 is not this build's 2");
    // valid JSON with a wrong count fails the manifest's own checksum
    let text = String::from_utf8(keep_m.clone()).unwrap();
    let n = json_u64(&text, "generated_all");
    std::fs::write(&manifest, text.replace(&format!("\"generated_all\": {n}"), &format!("\"generated_all\": {}", n + 1))).unwrap();
    refuse(&base, "manifest.json is corrupt: its contents do not match its checksum");
    std::fs::write(&manifest, &keep_m).unwrap();

    // a new checkpoint goes in an empty directory, so no save removes a file it did not write
    let full = fresh("not-empty");
    std::fs::create_dir_all(&full).unwrap();
    std::fs::write(full.join("notes.txt"), "mine").unwrap();
    refuse(&["gen-cpu-bfs", "--model", "german_cmp", "--skip-liveness", "--checkpoint", s(&full)], "checkpoints go in a new or empty directory");
    assert_eq!(listing(&full), ["lock", "notes.txt"]);

    // a second run on a directory in use is refused rather than saving over the first
    {
        let held = std::fs::File::open(dir.join("lock")).unwrap();
        held.try_lock().unwrap();
        refuse(&base, "another run is using this checkpoint directory");
    }

    // restored, the checkpoint resumes to TLC's counts
    let o = host(&base, None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), GERMAN);
}

#[test]
fn a_nearly_full_compact_set_resumes_in_the_same_size() {
    // 144 buckets hold German's 1107 states with almost none to spare, more than
    // inserts in another order would fit, so the resumed run must make them in the first's
    let args = |extra: &[&str]| {
        let mut a = vec!["gen-cpu-bfs", "--model", "german_cmp", "--threads", "1", "--skip-liveness", "--slots", "131072", "--compact", "144"];
        a.extend_from_slice(extra);
        a.into_iter().map(String::from).collect::<Vec<_>>()
    };
    let dir = fresh("compact-full");
    let d = s(&dir).to_string();
    let a = args(&["--checkpoint", &d, "--checkpoint-interval", "0"]);
    let o = host(&a.iter().map(String::as_str).collect::<Vec<_>>(), Some(14));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    let a = args(&["--recover", &d]);
    let o = host(&a.iter().map(String::as_str).collect::<Vec<_>>(), None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), GERMAN);
}

#[test]
fn an_interrupted_save_leaves_the_last_checkpoint() {
    // what a run killed in the middle of a save leaves: the next checkpoint's data still
    // under its staging name and a half-written manifest beside the committed one
    let dir = pause("german_cmp", Mode::Plain, 10, "interrupted");
    let staged = dir.join("ckpt-10.tmp");
    std::fs::create_dir(&staged).unwrap();
    std::fs::write(staged.join("visited.bin"), [7u8; 100]).unwrap();
    std::fs::write(dir.join("manifest.json.tmp"), "{\"format\": \"warpspec-chec").unwrap();
    // names a save never makes are someone else's, which no save removes
    std::fs::create_dir(dir.join("ckpt-notes")).unwrap();
    std::fs::create_dir(dir.join("ckpt-3-old")).unwrap();
    std::fs::create_dir(dir.join("ckpt-999")).unwrap();
    std::fs::write(dir.join("ckpt-999").join("notes.txt"), "mine").unwrap();
    let o = run("german_cmp", Mode::Plain, &["--recover", s(&dir), "--checkpoint-interval", "0"], Some(14));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    // the next save cleared what the interrupted one left
    assert_eq!(listing(&dir), ["ckpt-13", "ckpt-3-old", "ckpt-999", "ckpt-notes", "lock", "manifest.json"]);
    assert_eq!(listing(&dir.join("ckpt-999")), ["notes.txt"]);
    let o = run("german_cmp", Mode::Plain, &["--recover", s(&dir)], None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), GERMAN);

    // a first save that never committed leaves no checkpoint, and the same --checkpoint
    // starts over in its place
    let first = fresh("first-save");
    std::fs::create_dir_all(first.join("ckpt-0.tmp")).unwrap();
    std::fs::write(first.join("ckpt-0.tmp").join("visited.bin"), [7u8; 100]).unwrap();
    std::fs::write(first.join("manifest.json.tmp"), "{").unwrap();
    std::fs::write(first.join("lock"), "").unwrap();
    let o = run("german_cmp", Mode::Plain, &["--checkpoint", s(&first), "--checkpoint-interval", "0"], Some(5));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    assert_eq!(listing(&first), ["ckpt-4", "lock", "manifest.json"]);

    // a run killed at any moment, mid-save included, leaves a checkpoint that resumes exactly
    for wait_ms in [40, 150, 400] {
        let dir = fresh(&format!("killed-{wait_ms}"));
        let mut child = warpspec_host()
            .args(["gen-cpu-bfs", "--model", "pc_r2", "--threads", "2", "--skip-liveness", "--compact", "262144", "--checkpoint", s(&dir), "--checkpoint-interval", "0"])
            .env_remove(PAUSE_AT)
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        while !dir.join("manifest.json").exists() {
            std::thread::sleep(Duration::from_millis(5));
        }

        std::thread::sleep(Duration::from_millis(wait_ms));
        let _ = child.kill();
        let _ = child.wait();
        let o = run("pc_r2", Mode::Compact, &["--recover", s(&dir)], None);
        assert!(o.status.success(), "killed after {wait_ms} ms: {}", stderr(&o));
        assert_eq!(counts(&json(&o)), LARGE, "killed after {wait_ms} ms");
    }
}

#[cfg(unix)]
#[test]
fn sigterm_pauses_at_the_next_level() {
    let dir = fresh("sigterm");
    let child = warpspec_host()
        .args(["gen-cpu-bfs", "--model", "pc_r2", "--threads", "1", "--skip-liveness", "--checkpoint", s(&dir), "--checkpoint-interval", "0"])
        .env_remove(PAUSE_AT)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    while !dir.join("manifest.json").exists() {
        std::thread::sleep(Duration::from_millis(5));
    }

    let killed = Command::new("kill").args(["-TERM", &child.id().to_string()]).status().unwrap();
    assert!(killed.success());
    let o = child.wait_with_output().unwrap();
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    let v = json(&o);
    let at = v["depth"].as_u64().unwrap();
    assert!(at < LARGE.2 && v["checkpoint"]["depth"].as_u64() == Some(at), "{v}");
    let o = run("pc_r2", Mode::Plain, &["--recover", s(&dir)], None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), LARGE);
}

#[test]
fn recover_keeps_the_deadlock_check_of_the_saving_run() {
    // TraceDeadlock deadlocks expanding depth 2, after the checkpoint at depth 2
    let dir = pause("trace_deadlock", Mode::Plain, 2, "deadlock-checked");
    let o = run("trace_deadlock", Mode::Plain, &["--recover", s(&dir), "--no-deadlock"], None);
    assert!(!o.status.success());
    assert!(stderr(&o).contains("resume with --no-deadlock exactly when the saving run had it"), "{}", stderr(&o));

    // saved and resumed under --no-deadlock, the run ends with TLC's CHECK_DEADLOCK FALSE counts
    let dir = fresh("deadlock-unchecked");
    let o = run("trace_deadlock", Mode::Plain, &["--checkpoint", s(&dir), "--checkpoint-interval", "0", "--no-deadlock"], Some(2));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
    let o = run("trace_deadlock", Mode::Plain, &["--recover", s(&dir), "--no-deadlock"], None);
    assert!(o.status.success(), "{}", stderr(&o));
    assert_eq!(counts(&json(&o)), (13, 15, 7));
}
