//! Pause and resume (`--checkpoint`, `--recover`): a search paused at a level boundary and
//! recovered, under the plain table, the compact set or the spill tier and across them, must
//! end with TLC's counts and verdicts; a recovered run that fails must give the full trace
//! from Init; and `--recover` must refuse another model's checkpoint or a damaged one

mod support;

use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;

use serde_json::Value;
use support::{Counts, End, Job, artifact, listing, path};
use warpspec_abi::wire::claim::Encoding;

fn fresh(name: &str) -> PathBuf {
    support::fresh("checkpoint", name)
}

/// The number after `"key": ` in a pretty-printed manifest
fn json_u64(text: &str, key: &str) -> u64 {
    let at = text.find(&format!("\"{key}\": ")).unwrap() + key.len() + 4;
    text[at..].split(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()
}

/// How a run keeps its visited set: the plain table, the compact set, or the spill tier with
/// everything in files, as `tests/spill.rs` forces it
#[derive(Clone, Copy, Debug)]
enum Mode {
    Plain,
    Compact,
    Spill,
}

<<<<<<< HEAD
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
||||||| 3e86a7b80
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
    let dir = fresh(name);
    let o = run(model, save, &["--checkpoint", s(&dir), "--checkpoint-interval", "0"], Some(at));
    assert_eq!(o.status.code(), Some(3), "{model} {save:?} should pause: {}", stderr(&o));
    let v = json(&o);
    assert_eq!(v["status"], "paused");
    assert_eq!(v["depth"].as_u64(), Some(at), "{model} {save:?}");
    // every level's end up to the pause saved once, and each save replaced the one before
    assert_eq!(v["checkpoint"]["saves"].as_u64(), Some(at), "{v}");
    assert_eq!(v["checkpoint"]["depth"].as_u64(), Some(at));
    assert_eq!(listing(&dir), [format!("ckpt-{}", at - 1), "lock".into(), "manifest.json".into()], "{model} {save:?}");
    dir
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
=======
/// A safety search of `model` on four workers in `mode`
fn job(model: &str, mode: Mode) -> Job {
    let job = Job::new(model).request(|r| r.liveness = false).workers(4);
    match mode {
        Mode::Plain => job,
        Mode::Compact => job.flags(&["--compact", "262144"]),
        Mode::Spill => {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let dir = fresh(&format!("spill-{model}-{}", NEXT.fetch_add(1, Ordering::Relaxed)));
            job.flags(&["--compact", "16", "--slots", "64", "--spill", path(&dir), "--spill-ram", "0"])
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
}

fn recover(job: Job, dir: &Path) -> Job {
    job.flags(&["--recover", path(dir)])
}

/// `job`, saving every level's end into `dir` and pausing at `at`
fn saving(job: Job, dir: &Path, at: u64) -> Job {
    job.flags(&["--checkpoint", path(dir), "--checkpoint-interval", "0"]).pause_at(at)
}

/// Pauses `model` at `at` under `mode`, checking the paused claim and the directory, and
/// returns the directory
fn pause(model: &str, mode: Mode, at: u64, name: &str) -> PathBuf {
    let dir = fresh(name);
    let ran = saving(job(model, mode), &dir, at).run();
    assert_eq!(ran.end(), End::Paused, "{model} {mode:?}");
    // every level's end up to the pause saved once, and each save replaced the one before
    let report = ran.checkpoint();
    assert_eq!((report["saves"].as_u64(), report["depth"].as_u64()), (Some(at), Some(at)), "{model} {mode:?}: {report}");
    assert_eq!(listing(&dir), [format!("ckpt-{}", at - 1), "lock".into(), "manifest.json".into()], "{model} {mode:?}");
    dir
}

/// Pauses `job` at `at`, saving there alone
fn pause_once(job: Job, at: u64, name: &str) -> (PathBuf, Value) {
    let dir = fresh(name);
    let ran = job.flags(&["--checkpoint", path(&dir)]).pause_at(at).run();
    assert_eq!(ran.end(), End::Paused, "{name}");
    let report = ran.checkpoint().clone();
    assert_eq!((report["saves"].as_u64(), report["depth"].as_u64()), (Some(1), Some(at)), "{name}: {report}");
    assert_eq!(listing(&dir), ["ckpt-0", "lock", "manifest.json"], "{name}");
    (dir, report)
}

/// German's protocol under SYMMETRY
const GERMAN: Counts = (1107, 3281, 19);

/// A model large enough to be stopped as it searches
const LARGE: Counts = (1_321_761, 16_959_159, 28);

#[test]
fn recovered_runs_keep_tlc_counts_in_every_mode() {
    let modes = [Mode::Plain, Mode::Compact, Mode::Spill];
    assert_eq!(job("german_cmp", Mode::Plain).run().passed(), GERMAN, "uninterrupted");
    for save in modes {
        for resume in modes {
            let dir = pause("german_cmp", save, 9, &format!("german-{save:?}-{resume:?}"));
            let ran = recover(job("german_cmp", resume), &dir).run();
            assert_eq!(ran.passed(), GERMAN, "saved {save:?}, resumed {resume:?}");
            assert_eq!(ran.checkpoint()["recovered_depth"], 9, "saved {save:?}, resumed {resume:?}");
        }
    }
}

#[test]
fn a_checkpoint_past_the_memory_budget_resumes_in_memory_and_in_files() {
    let spill = fresh("budget-spill");
    let plain = || job("german_cmp", Mode::Plain);
    let budget = || plain().flags(&["--spill", path(&spill), "--spill-ram", "4096"]);
    let (dir, report) = pause_once(budget(), 14, "budget");
    assert_eq!(report["mode"], "spill", "{report}");
    for (name, job, mode) in [("budget", budget(), "spill"), ("grown", plain(), "plain"), ("fixed", plain().flags(&["--slots", "1107"]), "plain")] {
        // a resumed run saves only where it pauses or its interval passes, so each one here
        // starts from the same checkpoint
        let ran = recover(job, &dir).run();
        assert_eq!(ran.passed(), GERMAN, "{name}");
        assert_eq!((&ran.checkpoint()["mode"], &ran.checkpoint()["recovered_depth"]), (&mode.into(), &14.into()), "{name}");
    }
    // each run's spill directory goes when it ends
    assert_eq!(listing(&spill), [""; 0]);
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
fn a_violation_past_the_spill_point_after_recovery_gives_the_whole_trace() {
    // trace_hanoi fails its invariant deep in the search, which a 256-byte budget spills early
    let spill = fresh("violation-spill");
    let budget = || job("trace_hanoi", Mode::Plain).flags(&["--spill", path(&spill), "--spill-ram", "256"]);
    let whole = job("trace_hanoi", Mode::Plain).flags(&["--slots", "1048576"]).run();
    let (dir, report) = pause_once(budget(), 8, "violation");
    assert_eq!(report["mode"], "spill", "{report}");
    let resumed = recover(budget(), &dir).run();
    assert_eq!(resumed.safety(), whole.safety());
    let (what, trace) = whole.safety();
    assert_eq!((what.as_str(), trace.len()), ("invariant NotSolved", 32));
}

#[test]
fn a_run_pauses_and_resumes_more_than_once() {
    let dir = pause("german_cmp", Mode::Spill, 5, "twice");
    // the second leg checkpoints into the directory it resumed from, after the first's seq
    let ran = recover(job("german_cmp", Mode::Compact), &dir).flags(&["--checkpoint-interval", "0"]).pause_at(13).run();
    assert_eq!(ran.end(), End::Paused);
    let report = ran.checkpoint();
    assert_eq!((report["depth"].as_u64(), report["saves"].as_u64()), (Some(13), Some(8)), "{report}");
    assert_eq!(listing(&dir), ["ckpt-12", "lock", "manifest.json"]);
    assert_eq!(recover(job("german_cmp", Mode::Plain), &dir).run().passed(), GERMAN);
}

#[test]
fn a_violation_after_recovery_gives_the_whole_trace() {
    // trace_diehard fails NotSolved at depth 6, and trace_deadlock deadlocks expanding depth
    // 2, both after the checkpoint at depth 2
    for (model, want, states) in [("trace_diehard", "invariant NotSolved", 7), ("trace_deadlock", "deadlock", 3)] {
        for mode in [Mode::Plain, Mode::Compact, Mode::Spill] {
            let whole = job(model, mode).run();
            let (what, trace) = whole.safety();
            assert_eq!((what.as_str(), trace.len()), (want, states), "{model} {mode:?}");
            let dir = pause(model, mode, 2, &format!("{model}-{mode:?}"));
            let resumed = recover(job(model, mode), &dir).run();
            assert_eq!(resumed.safety(), (what, trace), "{model} {mode:?}");
            assert_eq!(resumed.counts(), whole.counts(), "{model} {mode:?}");
        }
    }
}

#[test]
fn a_checkpoint_keyed_on_128_bits_resumes_only_under_fp128() {
    let german = |flags: &[&str]| job("german_cmp", Mode::Plain).flags(flags);
    // saved and resumed under --fp128, in a fixed table and one that grows, the run ends with
    // TLC's counts
    for (name, sizing) in [("fp128-fixed", &["--slots", "2097152"][..]), ("fp128-grown", &[])] {
        let wide = || german(sizing).flags(&["--fp128"]);
        let (dir, _) = pause_once(wide(), 9, name);
        // keyed on 64 bits, the resumed run could merge states the saved one keeps apart
        let why = recover(german(sizing), &dir).refused();
        assert!(why.contains("the checkpoint keys its visited set on 128-bit fingerprints and this run on 64; resume with --fp128"), "{name}: {why}");
        let why = recover(job("german_cmp", Mode::Compact), &dir).refused();
        assert!(why.contains("on 128-bit fingerprints and this run on 64"), "{name}: {why}");
        let ran = recover(wide(), &dir).run();
        assert_eq!(ran.passed(), GERMAN, "{name}");
        assert_eq!(ran.checkpoint()["recovered_depth"], 9, "{name}");
    }

    let dir = pause("german_cmp", Mode::Plain, 9, "fp64");
    let why = recover(german(&["--fp128"]), &dir).refused();
    assert!(why.contains("the checkpoint keys its visited set on 64-bit fingerprints and this run on 128; resume without --fp128"), "{why}");

    // a violation after the checkpoint gives the uninterrupted run's trace
    let wide = || job("trace_diehard", Mode::Plain).flags(&["--fp128"]);
    let dir = fresh("fp128-trace");
    assert_eq!(saving(wide(), &dir, 2).run().end(), End::Paused);
    let (what, trace) = recover(wide(), &dir).run().safety();
    assert_eq!((what.as_str(), trace.len()), ("invariant NotSolved", 7));
    assert_eq!((what, trace), wide().run().safety());
}

#[test]
fn recover_refuses_other_models_and_damaged_checkpoints() {
    let refuse = |job: Job, want: &str| {
        let why = job.refused();
        assert!(why.contains(want), "wanted {want:?} in {why}");
    };
    let dir = pause("german_cmp", Mode::Plain, 5, "damaged");
    let german = || job("german_cmp", Mode::Plain);
    let again = || recover(german(), &dir);
    refuse(recover(job("lm_c6", Mode::Plain), &dir), "the checkpoint is of a different model");
    refuse(recover(job("ewd998big_n4", Mode::Plain), &dir), "the checkpoint is of a different model");
    // the same model's name and width, built from another spec, cfg or flags
    let rebuilt = |r: &mut warpspec_abi::wire::claim::Request| r.encoding = Encoding::Packed { artifact: artifact(0x5a) };
    refuse(again().request(rebuilt), "the checkpoint is of a different model");
    // a fresh run must not overwrite a checkpoint it did not resume
    refuse(german().flags(&["--checkpoint", path(&dir)]), "holds a checkpoint already; resume it with --recover");
    refuse(german().flags(&["--checkpoint-interval", "5"]), "--checkpoint-interval spaces the checkpoints");
    refuse(recover(german(), &fresh("empty")), "no checkpoint here (manifest.json is missing)");

    let data = dir.join("ckpt-4");
    let manifest = dir.join("manifest.json");
    let keep = std::fs::read_to_string(&manifest).unwrap();

    // a flipped byte keeps the size, so only the checksum sees it
    for name in ["visited.bin", "lineage.bin", "frontier.bin"] {
        let file = data.join(name);
        let saved = std::fs::read(&file).unwrap();
        let mut bad = saved.clone();
        bad[saved.len() / 2] ^= 0x40;
        std::fs::write(&file, &bad).unwrap();
        refuse(again(), "is corrupt: its contents differ from what the checkpoint saved");
        std::fs::write(&file, &saved[..saved.len() - 8]).unwrap();
        refuse(again(), "is truncated or corrupt");
        std::fs::write(&file, &saved).unwrap();
    }

    let version = json_u64(&keep, "version");
    let generated = json_u64(&keep, "generated_all");
    let edited = |key: &str, from: u64, to: u64| keep.replace(&format!("\"{key}\": {from}"), &format!("\"{key}\": {to}"));
    for (text, want) in [
        (keep[..keep.len() / 2].to_owned(), "manifest.json is corrupt or truncated".to_owned()),
        (edited("version", version, 1), format!("an older WarpSpec release saved this checkpoint (format version 1, this release reads {version})")),
        (edited("version", version, 99), format!("a newer WarpSpec release saved this checkpoint (format version 99, this release reads {version})")),
        // valid JSON with a wrong count fails the manifest's own checksum
        (edited("generated_all", generated, generated + 1), "manifest.json is corrupt: its contents do not match its checksum".into()),
    ] {
        std::fs::write(&manifest, text).unwrap();
        refuse(again(), &want);
    }
    std::fs::write(&manifest, &keep).unwrap();

    // a new checkpoint goes in an empty directory, so no save removes a file it did not write
    let full = fresh("not-empty");
    std::fs::write(full.join("notes.txt"), "mine").unwrap();
    refuse(german().flags(&["--checkpoint", path(&full)]), "checkpoints go in a new or empty directory");
    assert_eq!(listing(&full), ["lock", "notes.txt"]);

    // a second run on a directory in use is refused rather than saving over the first
    {
        let held = std::fs::File::open(dir.join("lock")).unwrap();
        held.try_lock().unwrap();
        refuse(again(), "another run is using this checkpoint directory");
    }

    // restored, the checkpoint resumes to TLC's counts
    assert_eq!(again().run().passed(), GERMAN);
}

#[test]
fn a_nearly_full_compact_set_resumes_in_the_same_size() {
    // 144 buckets hold German's 1107 states with almost none to spare, more than
    // inserts in another order would fit, so the resumed run must make them in the first's
    let german = || Job::new("german_cmp").request(|r| r.liveness = false).workers(1).flags(&["--slots", "131072", "--compact", "144"]);
    let dir = fresh("compact-full");
    assert_eq!(saving(german(), &dir, 14).run().end(), End::Paused);
    assert_eq!(recover(german(), &dir).run().passed(), GERMAN);
}

#[test]
fn an_interrupted_save_leaves_the_last_checkpoint() {
    let german = || job("german_cmp", Mode::Plain);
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
    let ran = recover(german(), &dir).flags(&["--checkpoint-interval", "0"]).pause_at(14).run();
    assert_eq!(ran.end(), End::Paused);
    // the next save cleared what the interrupted one left
    assert_eq!(listing(&dir), ["ckpt-13", "ckpt-3-old", "ckpt-999", "ckpt-notes", "lock", "manifest.json"]);
    assert_eq!(listing(&dir.join("ckpt-999")), ["notes.txt"]);
    assert_eq!(recover(german(), &dir).run().passed(), GERMAN);

    // a first save that never committed leaves no checkpoint, and the same --checkpoint
    // starts over in its place
    let first = fresh("first-save");
    std::fs::create_dir_all(first.join("ckpt-0.tmp")).unwrap();
    std::fs::write(first.join("ckpt-0.tmp").join("visited.bin"), [7u8; 100]).unwrap();
    std::fs::write(first.join("manifest.json.tmp"), "{").unwrap();
    std::fs::write(first.join("lock"), "").unwrap();
    assert_eq!(saving(german(), &first, 5).run().end(), End::Paused);
    assert_eq!(listing(&first), ["ckpt-4", "lock", "manifest.json"]);

    // a run killed at any moment, mid-save included, leaves a checkpoint that resumes exactly
    for wait_ms in [40, 150, 400] {
        let dir = fresh(&format!("killed-{wait_ms}"));
        let large = job("pc_r2", Mode::Compact).flags(&["--checkpoint", path(&dir), "--checkpoint-interval", "0"]);
        let mut child = large.command().stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
        while !dir.join("manifest.json").exists() {
            std::thread::sleep(Duration::from_millis(5));
        }

        std::thread::sleep(Duration::from_millis(wait_ms));
        let _ = child.kill();
        let _ = child.wait();
        assert_eq!(recover(job("pc_r2", Mode::Compact), &dir).run().passed(), LARGE, "killed after {wait_ms} ms");
    }
}

#[cfg(unix)]
#[test]
fn sigterm_pauses_at_the_next_level() {
    let dir = fresh("sigterm");
    let large = Job::new("pc_r2").request(|r| r.liveness = false).workers(1).flags(&["--checkpoint", path(&dir), "--checkpoint-interval", "0"]);
    let child = large.command().spawn().unwrap();
    while !dir.join("manifest.json").exists() {
        std::thread::sleep(Duration::from_millis(5));
    }

    let killed = std::process::Command::new("kill").args(["-TERM", &child.id().to_string()]).status().unwrap();
    assert!(killed.success());
    let ran = large.read(&child.wait_with_output().unwrap());
    assert_eq!(ran.end(), End::Paused);
    let at = ran.checkpoint()["depth"].as_u64().unwrap();
    assert!(at < LARGE.2, "{at}");
    assert_eq!(recover(job("pc_r2", Mode::Plain), &dir).run().passed(), LARGE);
}

#[test]
fn recover_keeps_the_deadlock_check_of_the_saving_run() {
    let locks = || job("trace_deadlock", Mode::Plain);
    // TraceDeadlock deadlocks expanding depth 2, after the checkpoint at depth 2
    let dir = pause("trace_deadlock", Mode::Plain, 2, "deadlock-checked");
    let why = recover(locks().no_deadlock(), &dir).refused();
    assert!(why.contains("resume with --no-deadlock exactly when the saving run had it"), "{why}");

    // saved and resumed under --no-deadlock, the run ends with TLC's CHECK_DEADLOCK FALSE counts
    let dir = fresh("deadlock-unchecked");
    assert_eq!(saving(locks().no_deadlock(), &dir, 2).run().end(), End::Paused);
    assert_eq!(recover(locks().no_deadlock(), &dir).run().passed(), (13, 15, 7));
}
