//! `warpspec cache status|clean|prune` over caches laid out as checks leave them, with files
//! warpspec did not write among them and other processes holding the cache's locks, and
//! `warpspec doctor` on this machine and with a generator or cache that is broken

#[path = "support/harness.rs"]
mod harness;

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, SystemTime};

use harness::{generator, json, plant_cache_file, stamp_nvrtc, stdout};
use serde_json::Value;

const DAY: u64 = 86_400;

/// Models as checks name them, used 30, 10 and 1 days ago
const OLD: &str = "aaaaaaaaaaaaaaaaaaaa";
const MID: &str = "bbbbbbbbbbbbbbbbbbbb";
const NEW: &str = "cccccccccccccccccccc";
const INPUT: &str = "inputs/0000000000000000000000000000000000000000000000000000000000000001.json";
const TARGET: &str = "targets/0123456789abcdef";
const NVRTC: &str = "nvrtc/12.9.86-linux-x86_64";

/// `warpspec` with no inherited cache or generator settings
fn bare(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_GEN")
        .env_remove("WARPSPEC_NO_GPU");
    cmd
}

fn cache(args: &[&str], dir: &Path) -> Output {
    bare(args)
        .arg("--cache-dir")
        .arg(dir)
        .output()
        .expect("run warpspec cache")
}

fn ok(o: &Output) {
    assert!(
        o.status.success(),
        "exit {:?}\nstdout: {}\nstderr: {}",
        o.status.code(),
        stdout(o),
        String::from_utf8_lossy(&o.stderr)
    );
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

/// Where a check keeps `rel` in the cache directory `dir`: `nvrtc/` and a stray `notes.txt`
/// directly in it, everything else in its layout, `v1/`
fn place(dir: &Path, rel: &str) -> PathBuf {
    if rel.starts_with("nvrtc") || rel == "notes.txt" {
        dir.join(rel)
    } else {
        dir.join("v1").join(rel)
    }
}

/// A file of `bytes` bytes where a check keeps `rel` in `dir` ([`place`]), last modified
/// `days_ago` days before now
fn file(dir: &Path, rel: &str, bytes: usize, days_ago: u64) -> PathBuf {
    file_at(&place(dir, rel), bytes, days_ago)
}

/// A file of `bytes` bytes at `path`, in the format and stamped directory a check leaves in the
/// layout ([`plant_cache_file`]), last modified `days_ago` days before now
fn file_at(path: &Path, bytes: usize, days_ago: u64) -> PathBuf {
    let path = path.to_path_buf();
    plant_cache_file(&path, bytes);
    let when = SystemTime::now() - Duration::from_secs(days_ago * DAY);
    File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(when)
        .unwrap();
    path
}

/// A cache as checks leave it: three models, a generator record, a build directory, a
/// kernel, a downloaded NVRTC, scratch, locks, and a file warpspec does not write
fn populated() -> tempfile::TempDir {
    let t = tempfile::tempdir().unwrap();
    let d = t.path();
    file(d, &format!("models/{OLD}/model.rs"), 1000, 30);
    file(d, &format!("models/{OLD}/source.txt"), 24, 30);
    file(d, &format!("models/{MID}/model.rs"), 2000, 10);
    file(d, &format!("models/{NEW}/model.rs"), 4000, 1);
    file(d, &format!("models/{NEW}/zero/abc/model.c"), 500, 1);
    file(d, INPUT, INPUT_BYTES as usize, 30);
    let target_marker = place(d, &format!("{TARGET}/.warpspec-target"));
    std::fs::create_dir_all(target_marker.parent().unwrap()).unwrap();
    std::fs::write(&target_marker, "warpspec-host-target\n0123456789abcdef\n").unwrap();
    {
        let when = SystemTime::now() - Duration::from_secs(5 * DAY);
        File::options()
            .write(true)
            .open(&target_marker)
            .unwrap()
            .set_modified(when)
            .unwrap();
    }
    file(d, &format!("{TARGET}/CACHEDIR.TAG"), 44, 5);
    file(d, &format!("{TARGET}/release/tla-gpu-host"), 7918, 5);
    file(d, "ptx/0123456789abcdef0123.ptx", 300, 5);
    file(d, &format!("{NVRTC}/lib/libnvrtc.so"), 7000, 20);
    assert_eq!(stamp_nvrtc(&place(d, NVRTC)), NVRTC_MANIFEST);
    file(d, "tmp/gen-123-456-0/model.rs", 10, 2);
    file(d, "build.lock", 0, 2);
    file(d, "runtime-0123456789abcdef.lock", 0, 2);
    file(d, "notes.txt", 5, 40);
    t
}

/// The `.warpspec-model` stamp of one model directory (`warpspec-model\n<key>\n`)
const MODEL_STAMP: u64 = 36;
/// The `.warpspec-scratch` stamp of `tmp/gen-123-456-0/`
const SCRATCH_STAMP: u64 = 31;
/// Size of the planted `v1/inputs/<key>.json` record (fits the `warpspec-inputs-v1` envelope)
const INPUT_BYTES: u64 = 200;
/// The `.warpspec-nvrtc` manifest of the planted NVRTC install: its two header lines and one
/// line for `lib/libnvrtc.so`
const NVRTC_MANIFEST: u64 = 17 + 27 + 86;
/// The planted NVRTC install: its library and manifest
const NVRTC_BYTES: u64 = 7000 + NVRTC_MANIFEST;

const POPULATED_BYTES: u64 = 1000
    + 24
    + 2000
    + 4000
    + 500
    + 3 * MODEL_STAMP
    + INPUT_BYTES
    + 8000
    + 300
    + NVRTC_BYTES
    + 10
    + SCRATCH_STAMP
    + 5;

fn area<'a>(status: &'a Value, name: &str) -> &'a Value {
    status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == name)
        .unwrap_or_else(|| panic!("no area {name} in {status}"))
}

#[test]
fn status_reports_an_empty_or_missing_cache() {
    let t = tempfile::tempdir().unwrap();
    let missing = t.path().join("nope");
    let o = cache(&["cache", "status", "--json"], &missing);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], false);
    assert_eq!(v["total_bytes"], 0);
    assert_eq!(v["entries"], 0);
    assert_eq!(v["oldest"], Value::Null);
    assert_eq!(v["areas"], serde_json::json!([]));
    assert!(!missing.exists(), "status created the cache directory");

    let o = cache(&["cache", "status"], &missing);
    ok(&o);
    assert!(stdout(&o).contains("does not exist yet"), "{}", stdout(&o));

    let o = cache(&["cache", "status", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], true);
    assert_eq!(v["total_bytes"], 0);
    assert_eq!(v["models"], 0);
}

#[test]
fn status_reports_a_populated_cache_by_area() {
    let t = populated();
    let o = cache(&["cache", "status", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["cache_dir"], t.path().to_str().unwrap());
    assert_eq!(v["total_bytes"], POPULATED_BYTES);
    assert_eq!(
        v["managed_bytes"],
        POPULATED_BYTES - NVRTC_BYTES - 10 - SCRATCH_STAMP - 5
    );
    assert_eq!(v["non_evicted_bytes"], NVRTC_BYTES + 10 + SCRATCH_STAMP + 5);
    assert_eq!(v["nvrtc_bytes"], NVRTC_BYTES);
    assert_eq!(v["max_bytes"], 128u64 << 20);
    assert_eq!(v["cap"]["mode"], "bounded");
    assert_eq!(v["cap"]["bytes"], 128u64 << 20);
    // the files planted, the four stamps and the NVRTC manifest
    assert_eq!(v["total_files"], 20);
    assert_eq!(v["models"], 3);
    // three models and a record, a target, a kernel, an NVRTC, a scratch dir, two locks and
    // the stray file
    assert_eq!(v["entries"], 11);
    let models = area(&v, "models");
    assert_eq!(models["managed"], true);
    assert_eq!(
        models["bytes"],
        1000 + 24 + 2000 + 4000 + 500 + 3 * MODEL_STAMP + INPUT_BYTES
    );
    assert_eq!(models["entries"], 4);
    assert_eq!(models["dirs"], serde_json::json!(["inputs", "models"]));
    assert_eq!(area(&v, "build")["bytes"], 8000);
    assert_eq!(area(&v, "build")["managed"], true);
    assert_eq!(area(&v, "kernels")["bytes"], 300);
    assert_eq!(area(&v, "kernels")["managed"], true);
    assert_eq!(area(&v, "nvrtc")["bytes"], NVRTC_BYTES);
    assert_eq!(area(&v, "nvrtc")["managed"], false);
    assert_eq!(area(&v, "locks")["entries"], 2);
    assert_eq!(area(&v, "locks")["managed"], false);
    assert_eq!(
        area(&v, "locks")["dirs"],
        serde_json::json!(["build.lock", "runtime-*.lock"])
    );
    assert_eq!(area(&v, "other")["bytes"], 5);
    assert_eq!(area(&v, "other")["managed"], false);

    let now = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    let oldest = v["oldest"]["unix"].as_u64().unwrap();
    let newest = v["newest"]["unix"].as_u64().unwrap();
    assert!(oldest.abs_diff(now - 40 * DAY) < 60, "oldest {oldest}");
    assert!(newest.abs_diff(now - DAY) < 60, "newest {newest}");
    assert!(v["oldest"]["utc"].as_str().unwrap().ends_with('Z'));

    let o = cache(&["cache", "status"], t.path());
    ok(&o);
    let text = stdout(&o);
    assert!(text.contains("3 models"), "{text}");
    assert!(text.contains("128.0 MiB cap"), "{text}");
    assert!(text.contains("non-evicted:"), "{text}");
    assert!(text.contains("nvrtc"), "{text}");
    assert!(text.contains("oldest entry: "), "{text}");
}

fn removed_names(v: &Value) -> Vec<String> {
    v["removed"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| {
            Path::new(r["path"].as_str().unwrap())
                .file_name()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect()
}

#[test]
fn prune_by_bytes_evicts_stale_and_least_recently_used_managed_entries() {
    let t = populated();
    let models = place(t.path(), "models");
    // managed prunable entries total 16032 bytes: stale target (8000), OLD (1024 + 36 stamp,
    // 30d), INPUT (100, 30d), MID (2000 + 36, 10d), ptx (300, 5d), NEW (4500 + 36, 1d). Under
    // 5000, the stale target goes first, then the oldest entries until ptx (300) + NEW (4536)
    // = 4836 remain
    let o = cache(
        &[
            "cache",
            "prune",
            "--max-bytes",
            "5000",
            "--dry-run",
            "--json",
        ],
        t.path(),
    );
    ok(&o);
    let v = json(&o);
    assert_eq!(v["dry_run"], true);
    let removed = removed_names(&v);
    assert_eq!(removed[0], "0123456789abcdef", "{removed:?}");
    assert_eq!(removed.len(), 4, "{removed:?}");
    assert!(removed.contains(&OLD.to_string()));
    assert!(removed.contains(&MID.to_string()));
    assert!(removed.iter().any(|n| n.ends_with(".json")));
    assert_eq!(
        v["freed_bytes"],
        8000 + 1024 + INPUT_BYTES + 2000 + 2 * MODEL_STAMP
    );
    assert_eq!(v["remaining_count"], 2);
    assert_eq!(v["remaining_bytes"], 4800 + MODEL_STAMP);
    assert!(models.join(OLD).exists() && models.join(MID).exists());
    assert!(place(t.path(), TARGET).exists() && place(t.path(), INPUT).exists());

    let o = cache(&["cache", "prune", "--max-bytes", "5000"], t.path());
    ok(&o);
    assert!(stdout(&o).contains("removed 4 entries"), "{}", stdout(&o));
    assert!(!models.join(OLD).exists());
    assert!(!models.join(MID).exists());
    assert!(!place(t.path(), TARGET).exists());
    assert!(!place(t.path(), INPUT).exists());
    assert!(models.join(NEW).join("zero/abc/model.c").exists());
    assert!(place(t.path(), "ptx/0123456789abcdef0123.ptx").exists());
    // nvrtc, tmp, locks and foreign files are never pruned
    assert!(place(t.path(), NVRTC).exists());
    assert!(place(t.path(), "tmp/gen-123-456-0/model.rs").exists());
    assert!(place(t.path(), "notes.txt").exists());

    // within the limit already: nothing to do
    let o = cache(&["cache", "prune", "--max-bytes", "1M", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 0);
    assert_eq!(v["max_bytes"], 1 << 20);
}

#[test]
fn prune_by_age_evicts_managed_entries_unused_that_long() {
    let t = populated();
    let o = cache(&["cache", "prune", "--max-age", "7", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["max_age_days"], 7);
    let removed = removed_names(&v);
    // the build directory of another runtime version goes whatever its age, as in the trim
    // after a check
    assert_eq!(removed.len(), 4, "{removed:?}");
    assert!(removed.contains(&OLD.to_string()));
    assert!(removed.contains(&MID.to_string()));
    assert!(removed.contains(&"0123456789abcdef".to_string()));
    assert!(removed.iter().any(|n| n.ends_with(".json")));
    assert_eq!(v["removed_count"], 4);
    assert_eq!(
        v["freed_bytes"],
        3024 + 2 * MODEL_STAMP + INPUT_BYTES + 8000
    );
    let models = place(t.path(), "models");
    assert!(!models.join(OLD).exists() && !models.join(MID).exists());
    assert!(!place(t.path(), INPUT).exists());
    assert!(models.join(NEW).exists());
    assert!(!place(t.path(), TARGET).exists());
    assert!(place(t.path(), "ptx/0123456789abcdef0123.ptx").exists());
    // nvrtc is 20 days old and is never pruned
    assert!(place(t.path(), NVRTC).exists());

    let o = bare(&["cache", "prune", "--max-age", "1", "--max-bytes", "1"])
        .output()
        .unwrap();
    assert!(!o.status.success(), "--max-age and --max-bytes together");
}

/// An age too long for a duration is refused when parsed, rather than wrapping to a short one
#[test]
fn prune_refuses_an_age_that_overflows() {
    let t = populated();
    for days in ["144115188075855872", "18446744073709551615", "-3", "soon"] {
        let o = cache(&["cache", "prune", "--max-age", days, "--json"], t.path());
        assert_eq!(o.status.code(), Some(1), "--max-age {days}");
        assert!(stderr(&o).contains("--max-age"), "{}", stderr(&o));
    }
    assert!(place(t.path(), "models").join(NEW).exists());
    assert!(place(t.path(), "models").join(OLD).exists());
}

#[test]
fn clean_keeps_nvrtc_locks_and_foreign_files_by_default() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--json"], d);
    ok(&o);
    let v = json(&o);
    for gone in ["models", "inputs", "targets", "ptx", "tmp"] {
        assert!(!place(d, gone).exists(), "{gone} survived");
    }
    for kept in [
        NVRTC,
        "build.lock",
        "runtime-0123456789abcdef.lock",
        "notes.txt",
    ] {
        assert!(place(d, kept).exists(), "{kept} was removed");
    }
    assert!(!v["areas"].as_array().unwrap().contains(&"nvrtc".into()));
    // three models, the record, the target, the kernel and the scratch directory
    assert_eq!(v["removed_count"], 7);
    assert_eq!(v["freed_bytes"], POPULATED_BYTES - NVRTC_BYTES - 5);
    assert_eq!(v["refused"], Value::Null);

    let o = cache(&["cache", "clean", "--nvrtc"], d);
    ok(&o);
    assert!(stdout(&o).contains("removed 1 entries"), "{}", stdout(&o));
    assert!(!place(d, NVRTC).exists());
    // the install lock clean took stays, as every lock does
    assert!(place(d, "nvrtc/install.lock").exists());
    assert!(place(d, "notes.txt").exists());
}

#[test]
fn clean_picks_areas_and_tolerates_a_missing_cache() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--models", "--json"], d);
    ok(&o);
    assert_eq!(json(&o)["areas"], serde_json::json!(["models"]));
    assert!(!place(d, "models").exists() && !place(d, "inputs").exists());
    assert!(place(d, "targets").exists() && place(d, "ptx").exists());

    let o = cache(&["cache", "clean", "--target"], d);
    ok(&o);
    assert!(!place(d, "targets").exists() && place(d, "ptx").exists());

    let o = cache(&["cache", "clean", "--all"], d);
    ok(&o);
    assert!(!place(d, NVRTC).exists() && !place(d, "ptx").exists());
    assert!(place(d, "build.lock").exists() && place(d, "notes.txt").exists());

    let missing = d.join("nope");
    let o = cache(&["cache", "clean", "--json"], &missing);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["exists"], false);
    assert_eq!(v["removed_count"], 0);
    assert!(!missing.exists());
    let o = cache(&["cache", "clean"], &missing);
    ok(&o);
    assert!(stdout(&o).contains("nothing to clean"), "{}", stdout(&o));
}

/// A directory that is not a cache, or a cache with a user's files among its entries, loses
/// only what warpspec names as it does: never a user's file or directory
#[test]
fn clean_and_prune_delete_only_what_warpspec_wrote() {
    let t = populated();
    let d = t.path();
    let foreign = [
        "models/README.md",
        "models/my-notes/plan.txt",
        "inputs/keep.json",
        "targets/mine/a.o",
        "target/keep.txt",
        "tmp/report.pdf",
        "tmp/project/src/main.rs",
        "spill/keep.bin",
        "nvrtc/my-cuda/lib.so",
        "ptx/hand-written.ptx",
        "digests/notes",
    ];
    for f in foreign {
        file(d, f, 7, 90);
    }

    let o = cache(&["cache", "prune", "--max-bytes", "0", "--json"], d);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 6, "{v}");
    for f in foreign {
        assert!(place(d, f).exists(), "prune removed {f}");
    }
    assert!(place(d, NVRTC).exists(), "prune removed nvrtc");
    assert!(
        place(d, "tmp/gen-123-456-0/model.rs").exists(),
        "prune removed tmp"
    );

    let o = cache(&["cache", "status", "--json"], d);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["models"], 0);
    assert_eq!(area(&v, "other")["entries"], foreign.len() as u64 + 1);

    let o = cache(&["cache", "clean", "--all", "--json"], d);
    ok(&o);
    for f in foreign {
        assert!(place(d, f).exists(), "clean removed {f}");
    }
    assert!(!place(d, INPUT).exists() && !place(d, TARGET).exists() && !place(d, NVRTC).exists());

    // a target/ with a user's file stays foreign even if CACHEDIR.TAG and tla-gpu-host appear
    file(d, "target/CACHEDIR.TAG", 10, 1);
    file(d, "target/release/tla-gpu-host", 10, 1);
    let o = cache(&["cache", "clean", "--target"], d);
    ok(&o);
    assert!(place(d, "target/keep.txt").exists());
    assert!(place(d, "target/release/tla-gpu-host").exists());

    // a pure legacy warpspec target/ (tagged, holding tla-gpu-host, no Cargo.toml or foreign
    // files) is removed atomically as one build unit
    let legacy = tempfile::tempdir().unwrap();
    file(legacy.path(), "target/CACHEDIR.TAG", 44, 10);
    file(legacy.path(), "target/release/tla-gpu-host", 80, 1);
    let o = cache(&["cache", "clean", "--target", "--json"], legacy.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 1, "{v}");
    assert_eq!(v["freed_bytes"], 124, "{v}");
    assert!(!place(legacy.path(), "target").exists());
}

/// Holding the in-use lock as a running check does keeps clean and prune from deleting
/// anything, and an NVRTC install in progress keeps nvrtc/ and its lock
#[test]
fn clean_and_prune_wait_for_processes_using_the_cache() {
    let t = populated();
    let d = t.path();
    let in_use = File::create(place(d, "cache.lock")).unwrap();
    in_use.lock_shared().unwrap();
    for args in [
        &["cache", "prune", "--max-bytes", "0", "--json"][..],
        &["cache", "clean", "--all", "--json"][..],
    ] {
        let o = cache(args, d);
        assert_eq!(o.status.code(), Some(1), "{args:?}: {}", stdout(&o));
        let v = json(&o);
        assert!(
            v["refused"].as_str().unwrap().contains("using the cache"),
            "{v}"
        );
        assert_eq!(v["removed_count"], 0);
    }
    for kept in [OLD, MID, NEW] {
        assert!(place(d, "models").join(kept).exists());
    }
    // a dry run deletes nothing, so it needs no lock
    ok(&cache(
        &["cache", "prune", "--max-bytes", "0", "--dry-run"],
        d,
    ));
    drop(in_use);

    let install = File::create(place(d, "nvrtc/install.lock")).unwrap();
    install.lock().unwrap();
    let o = cache(&["cache", "clean", "--all", "--json"], d);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert!(
        v["refused"].as_str().unwrap().contains("NVRTC install"),
        "{v}"
    );
    assert!(place(d, NVRTC).exists() && place(d, "nvrtc/install.lock").exists());
    // the other areas were cleaned
    assert!(!place(d, "models").exists());
    drop(install);

    let o = cache(&["cache", "clean", "--nvrtc"], d);
    ok(&o);
    assert!(!place(d, NVRTC).exists() && place(d, "nvrtc/install.lock").exists());
}

/// Holding a legacy lock (`build.lock`, `runtime-<hash>.lock`, `code/write.lock`) directly in
/// the cache directory, as a release before the layout (0.2.1) does during a runner build or
/// runtime install, keeps `cache clean` from deleting what such releases wrote there until the
/// lock is released. It says nothing about the layout, which no such release opens, so `cache
/// prune` and the layout's half of `cache clean` go ahead
#[test]
fn legacy_locks_keep_only_legacy_entries_from_clean() {
    for lock_rel in [
        "build.lock",
        "runtime-0123456789abcdef.lock",
        "code/write.lock",
    ] {
        let t = populated();
        let d = t.path();
        let legacy_model = file_at(&d.join(format!("models/{OLD}/model.rs")), 10, 30);
        let legacy_target = file_at(&d.join(format!("{TARGET}/CACHEDIR.TAG")), 44, 30);
        file_at(&d.join(format!("{TARGET}/release/tla-gpu-host")), 10, 30);
        let lock_path = d.join(lock_rel);
        std::fs::create_dir_all(lock_path.parent().unwrap()).unwrap();
        let held = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&lock_path)
            .unwrap();
        held.lock().unwrap();

        let o = cache(&["cache", "prune", "--max-bytes", "0", "--json"], d);
        ok(&o);
        let v = json(&o);
        assert_eq!(v["refused"], Value::Null, "{lock_rel} {v}");
        assert_eq!(v["removed_count"], 6, "{lock_rel} {v}");
        assert!(!place(d, "models").join(OLD).exists(), "{lock_rel}");

        let o = cache(&["cache", "clean", "--all", "--json"], d);
        assert_eq!(o.status.code(), Some(1), "{lock_rel}: {}", stdout(&o));
        let v = json(&o);
        assert!(
            v["refused"].as_str().unwrap().contains("older warpspec"),
            "{lock_rel} {v}"
        );
        assert!(!place(d, "tmp").exists(), "{lock_rel}: layout kept");
        assert!(!d.join(NVRTC).exists(), "{lock_rel}: nvrtc kept");
        assert!(legacy_model.exists(), "{lock_rel}: legacy model removed");
        assert!(legacy_target.exists(), "{lock_rel}: legacy target removed");

        drop(held);
        let v = json(&cache(&["cache", "clean", "--legacy", "--json"], d));
        assert_eq!(v["refused"], Value::Null, "{lock_rel} {v}");
        assert_eq!(v["removed_count"], 2, "{lock_rel} {v}");
        assert!(
            !legacy_model.exists() && !legacy_target.exists(),
            "{lock_rel}"
        );
        assert!(lock_path.exists(), "{lock_rel}: the lock was removed");
    }
}

/// A directory named like a warpspec cache entry (`targets/<hex>`, `models/<hex>`,
/// `runtime/<hex>`, `bundled/<hex>`, `target-oxide/sm_120`, `tmp/<scratch>`, `spill/<spill>`,
/// `nvrtc/<ver>`) that holds a foreign user file (such as `Bounds.tla`) is reported as `other`
/// and kept by `cache prune` and `cache clean --all`
#[test]
fn foreign_files_inside_hex_named_cache_trees_are_other_and_never_deleted() {
    let t = tempfile::tempdir().unwrap();
    let d = t.path();
    let witnesses = [
        "targets/0123456789abcdef/Bounds.tla",
        "targets/fedcba9876543210/release/Bounds.tla",
        "target-oxide/sm_120/Bounds.tla",
        "runtime/0123456789abcdef/Bounds.tla",
        "bundled/0123456789abcdef/gen/modules/Bounds.tla",
        "models/0123456789abcdef0123/Bounds.tla",
        "models/fedcba98765432101234/zero/abc/Bounds.tla",
        "tmp/gen-123-456-0/Bounds.tla",
        "spill/warpspec-spill-123-456/Bounds.tla",
        "nvrtc/12.9.86-linux-x86_64/Bounds.tla",
    ];
    // plant legitimate markers alongside foreign files on the mixed trees
    file(d, "targets/fedcba9876543210/CACHEDIR.TAG", 44, 10);
    file(d, "targets/fedcba9876543210/release/tla-gpu-host", 64, 10);
    file(d, "models/0123456789abcdef0123/model.rs", 32, 10);
    file(d, "models/fedcba98765432101234/model.rs", 32, 10);
    std::fs::create_dir_all(place(d, "bundled/0123456789abcdef/gen/modules")).unwrap();
    std::fs::write(
        place(d, "bundled/0123456789abcdef/.complete"),
        "0123456789abcdef",
    )
    .unwrap();
    std::fs::write(
        place(d, "bundled/0123456789abcdef/gen/modules/Bags.tla"),
        "",
    )
    .unwrap();
    for w in witnesses {
        file(d, w, 24, 30);
    }

    let st = json(&cache(&["cache", "status", "--json"], d));
    assert_eq!(st["managed_bytes"], 0, "{st}");
    assert_eq!(
        area(&st, "other")["entries"],
        witnesses.len() as u64,
        "{st}"
    );

    let p = json(&cache(&["cache", "prune", "--max-bytes", "0", "--json"], d));
    assert_eq!(p["removed_count"], 0, "{p}");
    let c = json(&cache(&["cache", "clean", "--all", "--json"], d));
    assert_eq!(c["removed_count"], 0, "{c}");
    for w in witnesses {
        assert!(place(d, w).exists(), "foreign file deleted: {w}");
    }
}

/// A check holds the in-use lock for as long as it runs, so a clean that starts meanwhile
/// is refused, and one after it finishes is not
#[cfg(unix)]
#[test]
fn a_running_check_keeps_its_cache() {
    let t = tempfile::tempdir().unwrap();
    let spec = t.path().join("Hold.tla");
    // the cache is located before the generator starts, so a generator that waits on a
    // file keeps the check, and its lock, alive
    std::fs::write(
        &spec,
        "---- MODULE Hold ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
    )
    .unwrap();
    std::fs::write(t.path().join("Hold.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let gen_wrapper = t.path().join("slow-gen");
    let release = t.path().join("release");
    std::fs::write(
        &gen_wrapper,
        format!(
            "#!/bin/sh\nwhile [ ! -e '{}' ]; do sleep 0.05; done\nexec '{}' \"$@\"\n",
            release.display(),
            generator().display()
        ),
    )
    .unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&gen_wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let cache_dir = t.path().join("cache");
    let check = bare(&["check", "--cpu", "--json", "--cache-dir"])
        .arg(&cache_dir)
        .arg(&spec)
        .env("WARPSPEC_GEN", &gen_wrapper)
        // tier 0 would check the spec in process without the generator
        .env("WARPSPEC_TIER0", "off")
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    // the check creates the cache and takes its lock before it runs the generator
    let lock = place(&cache_dir, "cache.lock");
    let start = std::time::Instant::now();
    while !lock.exists() {
        assert!(start.elapsed() < Duration::from_secs(30), "no cache.lock");
        std::thread::sleep(Duration::from_millis(20));
    }
    let o = cache(&["cache", "clean", "--json"], &cache_dir);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(json(&o)["refused"].is_string());

    std::fs::write(&release, "").unwrap();
    let out = check.wait_with_output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    ok(&cache(&["cache", "clean"], &cache_dir));
    assert!(!place(&cache_dir, "models").exists());
}

/// A --cache-dir that exists as a file is refused by every subcommand, as status refuses it
#[test]
fn a_cache_dir_that_is_a_file_is_refused() {
    let t = tempfile::tempdir().unwrap();
    let f = file_at(&t.path().join("plain-file"), 3, 0);
    for args in [
        &["cache", "status", "--json"][..],
        &["cache", "clean", "--json"][..],
        &["cache", "prune", "--max-bytes", "0", "--json"][..],
    ] {
        let o = cache(args, &f);
        assert_eq!(o.status.code(), Some(1), "{args:?}: {}", stdout(&o));
        let v = json(&o);
        assert!(
            v["error"].as_str().unwrap().contains("not a directory"),
            "{v}"
        );
    }
    assert!(f.is_file());
}

/// A cache path that is not UTF-8 is reported with its bytes replaced, in text and JSON
#[cfg(unix)]
#[test]
fn a_cache_dir_that_is_not_utf8_is_reported() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let t = tempfile::tempdir().unwrap();
    // one not created yet, which any file system can name
    let missing = t.path().join(OsStr::from_bytes(b"missing-\xff"));
    for json_out in [true, false] {
        let mut cmd = bare(&["cache", "status"]);
        if json_out {
            cmd.arg("--json");
        }
        let o = cmd.env("WARPSPEC_CACHE_DIR", &missing).output().unwrap();
        ok(&o);
        let shown = if json_out {
            json(&o)["cache_dir"].as_str().unwrap().to_string()
        } else {
            stdout(&o)
        };
        assert!(shown.contains("missing-\u{fffd}"), "{shown}");
    }
    for args in [&["cache", "clean", "--json"][..], &["doctor", "--json"][..]] {
        let o = bare(args)
            .env("WARPSPEC_CACHE_DIR", &missing)
            .env("WARPSPEC_GEN", generator())
            .output()
            .unwrap();
        ok(&o);
        json(&o);
    }

    let dir = t.path().join(OsStr::from_bytes(b"cache-\xff"));
    if std::fs::create_dir(&dir).is_err() {
        // a file system that only takes UTF-8 names, such as APFS, cannot hold it
        return;
    }
    file(&dir, &format!("models/{OLD}/model.rs"), 10, 1);
    for json_out in [true, false] {
        let mut cmd = bare(&["cache", "status"]);
        if json_out {
            cmd.arg("--json");
        }
        let o = cmd.env("WARPSPEC_CACHE_DIR", &dir).output().unwrap();
        ok(&o);
        if json_out {
            let v = json(&o);
            assert!(v["cache_dir"].as_str().unwrap().contains('\u{fffd}'));
            assert_eq!(v["models"], 1);
        }
    }
    let o = bare(&["doctor", "--json"])
        .env("WARPSPEC_CACHE_DIR", &dir)
        .env("WARPSPEC_GEN", generator())
        .output()
        .unwrap();
    ok(&o);
    assert!(json(&o)["cache"]["path"].is_string());
}

fn doctor(gen_path: &Path, json_out: bool, cache_dir: &Path) -> Output {
    let mut cmd = bare(&["doctor"]);
    if json_out {
        cmd.arg("--json");
    }
    cmd.arg("--cache-dir")
        .arg(cache_dir)
        .env("WARPSPEC_GEN", gen_path)
        .output()
        .expect("run warpspec doctor")
}

#[test]
fn doctor_reports_a_ready_machine() {
    let t = populated();
    let o = doctor(generator(), true, t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["ok"], true);
    assert_eq!(v["warpspec"]["version"], env!("CARGO_PKG_VERSION"));
    assert!(v["warpspec"]["path"].is_string());
    assert_eq!(v["generator"]["ok"], true);
    assert_eq!(v["generator"]["path"], generator().to_str().unwrap());
    assert_eq!(v["generator"]["version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(v["runtime"]["embedded"], true);
    assert_eq!(v["runtime"]["error"], serde_json::Value::Null);
    assert!(v["cpu"]["cores"].as_u64().unwrap() >= 1);
    assert_eq!(v["cpu"]["cranelift"]["ok"], true);
    assert!(v["cpu"]["cranelift"]["target"].is_string());
    assert_eq!(v["cache"]["ok"], true);
    assert_eq!(v["cache"]["path"], t.path().to_str().unwrap());
    assert_eq!(v["cache"]["writable"], true);
    assert_eq!(v["cache"]["bytes"], POPULATED_BYTES);
    for key in ["ok", "backend", "device", "error"] {
        assert!(v["gpu"].get(key).is_some(), "gpu.{key} missing: {v}");
    }
    assert!(v["rust"]["note"].is_string());
    assert!(v["hints"].is_array());

    let o = doctor(generator(), false, t.path());
    ok(&o);
    let text = stdout(&o);
    assert!(text.contains("tla-gpu-gen"), "{text}");
    assert!(text.contains("Cranelift JIT"), "{text}");
    assert!(text.contains("ready: "), "{text}");
}

/// The Metal probe on Apple silicon finds the GPU; named for Metal, so CI skips it on a runner
/// whose virtual GPU the Metal backend does not accept
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn doctor_finds_the_metal_gpu_on_apple_silicon() {
    let t = populated();
    let o = doctor(generator(), true, t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["gpu"]["backend"], "metal", "{v}");
    assert_eq!(v["gpu"]["ok"], true, "{v}");
    assert!(
        v["gpu"]["device"].as_str().unwrap().starts_with("Apple"),
        "{v}"
    );
}

#[test]
fn doctor_fails_without_a_generator() {
    let t = tempfile::tempdir().unwrap();
    let missing = t.path().join("no-such-tla-gpu-gen");
    let o = doctor(&missing, true, t.path());
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert_eq!(v["ok"], false);
    assert_eq!(v["generator"]["ok"], false);
    assert!(
        v["generator"]["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_GEN"),
        "{v}"
    );
    // the CPU and the cache still check out
    assert_eq!(v["cache"]["writable"], true);

    let o = doctor(&missing, false, t.path());
    assert_eq!(o.status.code(), Some(1));
    let text = stdout(&o);
    assert!(text.contains("FAIL"), "{text}");
    assert!(text.contains("not ready"), "{text}");
}

/// A program that runs but is not tla-gpu-gen, such as `true`, is no generator
#[cfg(unix)]
#[test]
fn doctor_fails_with_a_generator_that_is_not_tla_gpu_gen() {
    let t = tempfile::tempdir().unwrap();
    let fake = t.path().join("fake-gen");
    std::fs::write(&fake, "#!/bin/sh\necho 'something else 1.0'\n").unwrap();
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    for bogus in [Path::new("/usr/bin/true"), fake.as_path()] {
        let o = doctor(bogus, true, t.path());
        assert_eq!(
            o.status.code(),
            Some(1),
            "{}: {}",
            bogus.display(),
            stdout(&o)
        );
        let v = json(&o);
        assert_eq!(v["generator"]["ok"], false, "{v}");
        assert!(
            v["generator"]["error"]
                .as_str()
                .unwrap()
                .contains("is not tla-gpu-gen"),
            "{v}"
        );
    }
}

/// A cache directory that is a symlink to nothing, or a file, cannot hold a cache
#[test]
fn doctor_fails_with_a_cache_that_cannot_be_written() {
    let t = tempfile::tempdir().unwrap();
    let plain = file_at(&t.path().join("plain"), 1, 0);
    let broken: Vec<PathBuf> = vec![plain, t.path().join("plain/below")];
    #[cfg(unix)]
    let broken = {
        let link = t.path().join("dangling");
        std::os::unix::fs::symlink(t.path().join("gone"), &link).unwrap();
        let mut broken = broken;
        broken.push(link);
        broken
    };
    for dir in broken {
        let o = doctor(generator(), true, &dir);
        assert_eq!(
            o.status.code(),
            Some(1),
            "{}: {}",
            dir.display(),
            stdout(&o)
        );
        let v = json(&o);
        assert_eq!(v["cache"]["ok"], false, "{v}");
        assert_eq!(v["cache"]["writable"], false, "{v}");
        assert!(v["cache"]["error"].is_string(), "{v}");
    }
}

/// Invalid WARPSPEC_CACHE_MAX or WARPSPEC_CODE_CACHE_MAX stops checks, so doctor reports
/// `ok: false` and exits 1 with a hint in both JSON and text output
#[test]
fn doctor_fails_with_invalid_cache_cap_env() {
    let t = tempfile::tempdir().unwrap();
    for (var, val) in [
        ("WARPSPEC_CACHE_MAX", "bad"),
        ("WARPSPEC_CODE_CACHE_MAX", "5Q"),
    ] {
        let o = bare(&["doctor", "--json", "--cache-dir"])
            .arg(t.path())
            .env("WARPSPEC_GEN", generator())
            .env(var, val)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{var}={val}: {}", stdout(&o));
        let v = json(&o);
        assert_eq!(v["ok"], false, "{v}");
        assert_eq!(v["cache"]["ok"], false, "{v}");
        assert_eq!(v["cache"]["writable"], true, "{v}");
        assert!(
            v["cache"]["error"].as_str().unwrap().contains(var),
            "expected {var} in cache.error: {v}"
        );
        assert!(
            v["hints"]
                .as_array()
                .unwrap()
                .iter()
                .any(|h| h.as_str().unwrap().contains(var)),
            "expected {var} in hints: {v}"
        );

        let text_o = bare(&["doctor", "--cache-dir"])
            .arg(t.path())
            .env("WARPSPEC_GEN", generator())
            .env(var, val)
            .output()
            .unwrap();
        assert_eq!(text_o.status.code(), Some(1), "{var}={val}");
        let text = stdout(&text_o);
        assert!(text.contains("[FAIL] cache:"), "{text}");
        assert!(text.contains(var), "{text}");
        assert!(text.contains("not ready:"), "{text}");
    }
}

/// Regression for PR #149 r6 P1-4 (`doctor-v1-file`): when `<cache>/v1` exists as a regular file
/// or symlink (or `<cache>/v1/cache.lock` is not a regular file), `warpspec doctor` must report
/// `ok: false`, `cache.ok: false` and exit 1, matching `warpspec check`
#[test]
fn doctor_fails_when_v1_layout_is_file_symlink_or_non_regular_lock() {
    let t = tempfile::tempdir().unwrap();

    // case 1: <cache>/v1 is a regular file (exact repro from review-cases.sh)
    let file_cache = t.path().join("v1-file");
    std::fs::create_dir_all(&file_cache).unwrap();
    std::fs::write(file_cache.join("v1"), "review fixture\n").unwrap();
    let o = doctor(generator(), true, &file_cache);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert_eq!(v["ok"], false, "{v}");
    assert_eq!(v["cache"]["ok"], false, "{v}");
    assert_eq!(v["cache"]["writable"], false, "{v}");
    assert!(
        v["cache"]["error"]
            .as_str()
            .unwrap()
            .contains("not a real directory"),
        "{v}"
    );
    let text_o = doctor(generator(), false, &file_cache);
    assert_eq!(text_o.status.code(), Some(1));
    let text = stdout(&text_o);
    assert!(text.contains("[FAIL] cache:"), "{text}");
    assert!(text.contains("not a real directory"), "{text}");

    // case 2: <cache>/v1/cache.lock is a directory instead of a regular file
    let lock_dir_cache = t.path().join("v1-lock-dir");
    std::fs::create_dir_all(lock_dir_cache.join("v1/cache.lock")).unwrap();
    let o = doctor(generator(), true, &lock_dir_cache);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert_eq!(v["ok"], false, "{v}");
    assert_eq!(v["cache"]["ok"], false, "{v}");
    assert!(
        v["cache"]["error"]
            .as_str()
            .unwrap()
            .contains("not a regular file"),
        "{v}"
    );

    // case 3: <cache>/v1 is a symlink to another directory (or a dangling symlink)
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let real_target = t.path().join("real-target");
        std::fs::create_dir_all(&real_target).unwrap();
        for (name, dest) in [
            ("v1-symlink-dir", real_target.as_path()),
            ("v1-symlink-dangling", t.path().join("missing-v1").as_path()),
        ] {
            let c = t.path().join(name);
            std::fs::create_dir_all(&c).unwrap();
            symlink(dest, c.join("v1")).unwrap();
            let o = doctor(generator(), true, &c);
            assert_eq!(o.status.code(), Some(1), "{name}: {}", stdout(&o));
            let v = json(&o);
            assert_eq!(v["ok"], false, "{name}: {v}");
            assert_eq!(v["cache"]["ok"], false, "{name}: {v}");
            assert_eq!(v["cache"]["writable"], false, "{name}: {v}");
        }
    }
}

/// Regression for PR #149 r7 P1 (`doctor-symlinked-area`): an area directory of the layout that
/// is a symlink, or a file, or a lock a check takes that is a directory, stops `warpspec check`,
/// so `doctor` fails too, with `ok` and `cache.ok` false and exit 1, and leaves it in place
#[cfg(unix)]
#[test]
fn doctor_fails_when_a_layout_area_or_lock_is_not_what_a_check_uses() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let outside = t.path().join("outside");
    std::fs::create_dir_all(&outside).unwrap();
    let tla = t.path().join("Counter.tla");
    std::fs::write(
        &tla,
        "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nOk == x < 3\n====\n",
    )
    .unwrap();
    std::fs::write(
        t.path().join("Counter.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Ok\n",
    )
    .unwrap();
    for (name, plant) in [
        ("bundled-symlink", "bundled"),
        ("models-symlink", "models"),
        ("tmp-file", "tmp"),
        ("build-lock-dir", "build.lock"),
    ] {
        let c = t.path().join(name);
        let v1 = c.join("v1");
        std::fs::create_dir_all(&v1).unwrap();
        let at = v1.join(plant);
        match name {
            "tmp-file" => std::fs::write(&at, "not a directory\n").unwrap(),
            "build-lock-dir" => std::fs::create_dir(&at).unwrap(),
            _ => symlink(&outside, &at).unwrap(),
        }
        let o = doctor(generator(), true, &c);
        assert_eq!(o.status.code(), Some(1), "{name}: {}", stdout(&o));
        let v = json(&o);
        assert_eq!(v["ok"], false, "{name}: {v}");
        assert_eq!(v["cache"]["ok"], false, "{name}: {v}");
        assert!(
            v["cache"]["error"]
                .as_str()
                .unwrap()
                .contains(at.to_str().unwrap()),
            "{name}: {v}"
        );
        assert!(std::fs::symlink_metadata(&at).is_ok(), "{name}: removed");
        let text = doctor(generator(), false, &c);
        assert_eq!(text.status.code(), Some(1), "{name}: {}", stdout(&text));
    }
    // the repro's case: the check doctor vouches for fails on the symlinked bundled/ too
    let c = t.path().join("bundled-symlink");
    let o = bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--cache-dir",
    ])
    .arg(&c)
    .arg(&tla)
    .env("WARPSPEC_GEN", generator())
    .output()
    .unwrap();
    assert_ne!(o.status.code(), Some(0), "{}", stdout(&o));
    assert_eq!(std::fs::read_dir(&outside).unwrap().count(), 0);
}

/// Regression for PR #149 r7 P0 (`clean-before-layout`): `cache clean` in a cache directory with
/// no layout reads and deletes nothing in `v1/` or `nvrtc/`, and never creates the layout,
/// unless it is asked to remove `nvrtc/`, which it removes only under the layout's lock
#[test]
fn clean_without_a_layout_touches_neither_v1_nor_nvrtc_unlocked() {
    let t = tempfile::tempdir().unwrap();
    let d = t.path();
    let install = file(d, &format!("{NVRTC}/lib/libnvrtc.so"), 100, 3);
    stamp_nvrtc(&place(d, NVRTC));
    let o = cache(&["cache", "clean", "--json"], d);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 0, "{v}");
    assert!(!d.join("v1").exists(), "clean created the layout: {v}");
    assert!(install.is_file());

    let o = cache(&["cache", "clean", "--all", "--json"], d);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 1, "{v}");
    assert!(!install.exists(), "{v}");
    assert!(d.join("v1/cache.lock").is_file(), "{v}");
}

/// A JIT check of a small counter spec in `dir` on the cache directory `cache`
fn check_counter(dir: &Path, cache: &Path) -> Output {
    let tla = dir.join("DoctorTree.tla");
    std::fs::write(
        &tla,
        "---- MODULE DoctorTree ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
    )
    .unwrap();
    std::fs::write(dir.join("DoctorTree.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--cache-dir",
    ])
    .arg(cache)
    .arg(&tla)
    .env("WARPSPEC_GEN", generator())
    .output()
    .expect("run warpspec check")
}

/// Doctor's cache report on `cache`, with its exit status
fn doctor_cache(cache: &Path) -> (Option<i32>, Value) {
    let o = doctor(generator(), true, cache);
    let v = json(&o);
    (o.status.code(), v)
}

/// Regression for PR #149 r9 P2 (`doctor-bundled`): every check refuses an active
/// `bundled/<hash>/` holding a file it did not write or an edited module, and keeps it, so
/// doctor reports that cache as failed, by the same read-only rule, and changes nothing. A tree
/// of unmodified modules that is not finished is one the next check installs, which doctor
/// accepts
#[test]
fn doctor_fails_a_cache_whose_bundled_tree_every_check_refuses() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    ok(&check_counter(t.path(), &cache));
    let (code, v) = doctor_cache(&cache);
    assert_eq!(
        (code, &v["cache"]["ok"]),
        (Some(0), &Value::Bool(true)),
        "{v}"
    );

    let bundled: Vec<PathBuf> = std::fs::read_dir(cache.join("v1/bundled"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(bundled.len(), 1, "{bundled:?}");
    let tree = &bundled[0];
    let refused = |what: &str, needle: &str| {
        let (code, v) = doctor_cache(&cache);
        assert_eq!(code, Some(1), "{what}: {v}");
        assert_eq!(v["ok"], false, "{what}: {v}");
        assert_eq!(v["cache"]["ok"], false, "{what}: {v}");
        let error = v["cache"]["error"].as_str().unwrap_or_default();
        assert!(error.contains(needle), "{what}: {v}");
        let o = check_counter(t.path(), &cache);
        assert_eq!(o.status.code(), Some(1), "{what}: {}", stdout(&o));
    };

    let notes = tree.join("notes.txt");
    std::fs::write(&notes, "My own notes\n").unwrap();
    refused("an extra file", "notes.txt");
    assert_eq!(std::fs::read_to_string(&notes).unwrap(), "My own notes\n");
    std::fs::remove_file(&notes).unwrap();

    let bags = tree.join("gen/modules/Bags.tla");
    let original = std::fs::read_to_string(&bags).unwrap();
    let edited = format!("{original}\\* My own appended comment\n");
    std::fs::write(&bags, &edited).unwrap();
    refused("an edited module", "Bags.tla");
    assert_eq!(std::fs::read_to_string(&bags).unwrap(), edited);

    // with nothing of warpspec's left in it, a check refuses it as foreign too
    std::fs::remove_file(&bags).unwrap();
    refused("a tree with no module", "missing embedded files");

    // a tree of unmodified modules without its stamp is one the next check finishes, so doctor
    // accepts it and leaves it as it is
    std::fs::write(&bags, &original).unwrap();
    std::fs::remove_file(tree.join(".complete")).unwrap();
    let (code, v) = doctor_cache(&cache);
    assert_eq!(
        (code, &v["cache"]["ok"]),
        (Some(0), &Value::Bool(true)),
        "{v}"
    );
    assert!(!tree.join(".complete").exists(), "doctor repaired the tree");
    ok(&check_counter(t.path(), &cache));
    assert!(tree.join(".complete").is_file());
    assert_eq!(std::fs::read_to_string(&bags).unwrap(), original);
    let (code, v) = doctor_cache(&cache);
    assert_eq!(
        (code, &v["cache"]["ok"]),
        (Some(0), &Value::Bool(true)),
        "{v}"
    );
}

/// Regression for PR #149 r10 P0/P1: whenever `doctor` refuses an embedded tree (same-length
/// in-place edit in `bundled/<hash>/`, or an extra `.rs` file in `runtime/<hash>/`), `cache
/// status` reports it as `other` (never managed `runtime`) and `cache clean` preserves it
#[test]
fn doctor_and_cache_maintenance_agree_on_edited_bundled_and_extra_runtime_files() {
    let t = tempfile::tempdir().unwrap();
    let cache_dir = t.path().join("cache");
    ok(&check_counter(t.path(), &cache_dir));

    let bundled: Vec<PathBuf> = std::fs::read_dir(cache_dir.join("v1/bundled"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(bundled.len(), 1, "{bundled:?}");
    let tree = &bundled[0];
    let bags = tree.join("gen/modules/Bags.tla");
    let orig = std::fs::read(&bags).unwrap();
    // same-length 1-byte edit to Bags.tla
    let mut edited = orig.clone();
    edited[0] ^= 0x01;
    std::fs::write(&bags, &edited).unwrap();

    let (code, doc) = doctor_cache(&cache_dir);
    assert_eq!(code, Some(1), "{doc}");
    assert_eq!(doc["cache"]["ok"], false, "{doc}");

    let st = json(&cache(&["cache", "status", "--json"], &cache_dir));
    assert!(
        st["areas"]
            .as_array()
            .unwrap()
            .iter()
            .all(|a| a["name"] != "runtime"),
        "edited bundled tree still classified as runtime: {st}"
    );
    let cl = json(&cache(&["cache", "clean", "--json"], &cache_dir));
    assert_eq!(
        std::fs::read(&bags).unwrap(),
        edited,
        "cache clean deleted same-length edited bundled tree: {cl}"
    );
}

/// Regression for PR #149 r11 P2 (`repro-doctor`): an area directory of the layout that exists
/// but cannot be written, such as a `v1/tmp/` made read-only, fails `doctor` as it fails every
/// check that writes there, and once it is writable again `doctor` passes and the check runs
#[cfg(unix)]
#[test]
fn doctor_fails_when_an_existing_layout_area_is_read_only() {
    use std::os::unix::fs::PermissionsExt;
    let t = tempfile::tempdir().unwrap();
    let d = t.path().join("cache");
    let mode = |dir: &Path, mode: u32| {
        std::fs::set_permissions(dir, std::fs::Permissions::from_mode(mode)).unwrap();
    };
    for area in [
        "tmp", "models", "code", "inputs", "digests", "ptx", "cuda", "targets", "runtime",
        "bundled", "spill",
    ] {
        let dir = d.join("v1").join(area);
        std::fs::create_dir_all(&dir).unwrap();
        mode(&dir, 0o555);
        // a superuser writes through any mode, as a check run by one would
        if std::fs::write(dir.join("probe"), "").is_ok() {
            mode(&dir, 0o755);
            return;
        }
        let o = doctor(generator(), true, &d);
        let v = json(&o);
        let check = (area == "tmp").then(|| check_counter(t.path(), &d));
        mode(&dir, 0o755);
        assert_eq!(o.status.code(), Some(1), "{area}: {v}");
        assert_eq!(v["ok"], false, "{area}: {v}");
        assert_eq!(v["cache"]["ok"], false, "{area}: {v}");
        assert_eq!(v["cache"]["writable"], false, "{area}: {v}");
        let error = v["cache"]["error"].as_str().unwrap();
        assert!(error.contains(dir.to_str().unwrap()), "{area}: {v}");
        if let Some(check) = check {
            assert_eq!(check.status.code(), Some(1), "{}", stdout(&check));
            assert!(
                stdout(&check).contains("Permission denied"),
                "{}",
                stdout(&check)
            );
        }
    }
    let o = doctor(generator(), true, &d);
    ok(&o);
    assert_eq!(json(&o)["cache"]["writable"], true);
    ok(&check_counter(t.path(), &d));
}

/// Regression for PR #149 r12 P2: unreadable `v1/` or `v1/models/` (`chmod 000`) must return
/// exit 1 with an error from `cache prune` (both live and `--dry-run`), `cache clean --models`
/// and `cache status`, never exit 0 reporting zero remaining entries/bytes while data survives
#[cfg(unix)]
#[test]
fn unreadable_layout_and_area_fail_prune_and_clean() {
    use std::os::unix::fs::PermissionsExt;
    let t = tempfile::tempdir().unwrap();
    let d = t.path().join("cache");
    let key = "a".repeat(20);
    let model = d.join("v1/models").join(&key);
    std::fs::create_dir_all(&model).unwrap();
    std::fs::write(
        model.join(".warpspec-model"),
        format!("warpspec-model\n{key}\n"),
    )
    .unwrap();
    std::fs::write(model.join("model.rs"), "// cached model\n").unwrap();

    let mode = |dir: &Path, m: u32| {
        std::fs::set_permissions(dir, std::fs::Permissions::from_mode(m)).unwrap();
    };
    for (label, blocked) in [
        ("layout v1/", d.join("v1")),
        ("area v1/models/", d.join("v1/models")),
    ] {
        mode(&blocked, 0o000);
        if std::fs::read_dir(&blocked).is_ok() {
            // superuser bypasses mode 000
            mode(&blocked, 0o700);
            return;
        }
        let cmds: &[&[&str]] = &[
            &["cache", "prune", "--max-bytes", "0", "--json"],
            &["cache", "prune", "--max-bytes", "0", "--dry-run", "--json"],
            &["cache", "clean", "--models", "--json"],
            &["cache", "status", "--json"],
        ];
        let outputs: Vec<_> = cmds.iter().map(|args| cache(args, &d)).collect();
        mode(&blocked, 0o700);
        for (args, o) in cmds.iter().zip(outputs) {
            assert_eq!(
                o.status.code(),
                Some(1),
                "{label} {args:?}: stdout={} stderr={}",
                stdout(&o),
                String::from_utf8_lossy(&o.stderr)
            );
            let v = json(&o);
            assert!(
                v["error"].as_str().is_some_and(|e| !e.is_empty()),
                "{label} {args:?}: expected error in {v}"
            );
        }
        assert!(
            model.join("model.rs").is_file(),
            "{label} unexpectedly deleted model.rs"
        );
    }
}

/// Read-only `v1/build.lock`, `v1/runtime-<hash>.lock` or `v1/code/write.lock` (`chmod 0444`)
/// must fail `warpspec doctor` just as it fails checks that open those locks for writing
#[cfg(unix)]
#[test]
fn doctor_fails_when_a_layout_lock_is_read_only() {
    use std::os::unix::fs::PermissionsExt;
    let t = tempfile::tempdir().unwrap();
    let d = t.path().join("cache");
    ok(&check_counter(t.path(), &d));

    let v1 = d.join("v1");
    let runtime_lock = std::fs::read_dir(&v1)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().into_string().unwrap())
        .find(|n| n.starts_with("runtime-") && n.ends_with(".lock"))
        .expect("check created runtime-<hash>.lock");
    let locks = [
        v1.join("build.lock"),
        v1.join(&runtime_lock),
        v1.join("code/write.lock"),
    ];
    for lock in &locks {
        if !lock.exists() {
            std::fs::create_dir_all(lock.parent().unwrap()).unwrap();
            std::fs::write(lock, b"").unwrap();
        }
        std::fs::set_permissions(lock, std::fs::Permissions::from_mode(0o444)).unwrap();
        let can_write = std::fs::OpenOptions::new().write(true).open(lock).is_ok();
        if can_write {
            std::fs::set_permissions(lock, std::fs::Permissions::from_mode(0o644)).unwrap();
            return;
        }
        let o = doctor(generator(), true, &d);
        std::fs::set_permissions(lock, std::fs::Permissions::from_mode(0o644)).unwrap();
        let v = json(&o);
        assert_eq!(o.status.code(), Some(1), "{}: {v}", lock.display());
        assert_eq!(v["ok"], false, "{}: {v}", lock.display());
        assert_eq!(v["cache"]["ok"], false, "{}: {v}", lock.display());
        assert!(
            v["cache"]["error"]
                .as_str()
                .is_some_and(|e| e.contains(lock.file_name().unwrap().to_str().unwrap())),
            "{}: {v}",
            lock.display()
        );
    }
    let o = doctor(generator(), true, &d);
    ok(&o);
    assert_eq!(json(&o)["cache"]["ok"], true);
}
