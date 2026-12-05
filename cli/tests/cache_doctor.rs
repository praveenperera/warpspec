//! `warpspec cache status|clean|prune` over caches laid out as checks leave them, with files
//! warpspec did not write among them and other processes holding the cache's locks, and
//! `warpspec doctor` on this machine and with a generator or cache that is broken

#[path = "support/harness.rs"]
mod harness;

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, SystemTime};

use harness::{generator, json, stdout};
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

/// A file of `bytes` bytes at `dir/rel`, last modified `days_ago` days before now
fn file(dir: &Path, rel: &str, bytes: usize, days_ago: u64) -> PathBuf {
    let path = dir.join(rel);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(&path, vec![b'x'; bytes]).unwrap();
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
    file(d, INPUT, 100, 30);
    file(d, &format!("{TARGET}/release/runner"), 8000, 5);
    file(d, "ptx/0123456789abcdef0123.ptx", 300, 5);
    file(d, &format!("{NVRTC}/lib/libnvrtc.so"), 7000, 20);
    file(d, "tmp/gen-123-456-0/x", 10, 2);
    file(d, "build.lock", 0, 2);
    file(d, "runtime-0123456789abcdef.lock", 0, 2);
    file(d, "notes.txt", 5, 40);
    t
}

const POPULATED_BYTES: u64 = 1000 + 24 + 2000 + 4000 + 500 + 100 + 8000 + 300 + 7000 + 10 + 5;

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
    assert_eq!(v["total_files"], 13);
    assert_eq!(v["models"], 3);
    // three models and a record, a target, a kernel, an NVRTC, a scratch dir, two locks and
    // the stray file
    assert_eq!(v["entries"], 11);
    let models = area(&v, "models");
    assert_eq!(models["bytes"], 1000 + 24 + 2000 + 4000 + 500 + 100);
    assert_eq!(models["entries"], 4);
    assert_eq!(models["dirs"], serde_json::json!(["inputs", "models"]));
    assert_eq!(area(&v, "build")["bytes"], 8000);
    assert_eq!(area(&v, "kernels")["bytes"], 300);
    assert_eq!(area(&v, "nvrtc")["bytes"], 7000);
    assert_eq!(area(&v, "locks")["entries"], 2);
    assert_eq!(
        area(&v, "locks")["dirs"],
        serde_json::json!(["build.lock", "runtime-*.lock"])
    );
    assert_eq!(area(&v, "other")["bytes"], 5);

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
fn prune_by_bytes_evicts_least_recently_used_models() {
    let t = populated();
    let models = t.path().join("models");
    // the models take 7524 bytes; under 5000 only the newest (4500) stays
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
    assert_eq!(removed_names(&v), [OLD, MID]);
    assert_eq!(v["freed_bytes"], 1024 + 2000);
    assert_eq!(v["remaining_count"], 1);
    assert_eq!(v["remaining_bytes"], 4500);
    assert!(models.join(OLD).exists() && models.join(MID).exists());

    let o = cache(&["cache", "prune", "--max-bytes", "5000"], t.path());
    ok(&o);
    assert!(stdout(&o).contains("removed 2 entries"), "{}", stdout(&o));
    assert!(!models.join(OLD).exists());
    assert!(!models.join(MID).exists());
    assert!(models.join(NEW).join("zero/abc/model.c").exists());
    // pruning touches only models
    assert!(t.path().join(TARGET).exists());
    assert!(t.path().join(INPUT).exists());

    // within the limit already: nothing to do
    let o = cache(&["cache", "prune", "--max-bytes", "1M", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["removed_count"], 0);
    assert_eq!(v["max_bytes"], 1 << 20);
}

#[test]
fn prune_by_age_evicts_models_unused_that_long() {
    let t = populated();
    let o = cache(&["cache", "prune", "--max-age", "7", "--json"], t.path());
    ok(&o);
    let v = json(&o);
    assert_eq!(v["max_age_days"], 7);
    assert_eq!(removed_names(&v), [OLD, MID]);
    assert_eq!(v["removed_count"], 2);
    assert_eq!(v["freed_bytes"], 3024);
    let models = t.path().join("models");
    assert!(!models.join(OLD).exists() && !models.join(MID).exists());
    assert!(models.join(NEW).exists());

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
    assert!(t.path().join("models").join(NEW).exists());
    assert!(t.path().join("models").join(OLD).exists());
}

#[test]
fn clean_keeps_nvrtc_locks_and_foreign_files_by_default() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--json"], d);
    ok(&o);
    let v = json(&o);
    for gone in ["models", "inputs", "targets", "ptx", "tmp"] {
        assert!(!d.join(gone).exists(), "{gone} survived");
    }
    for kept in [
        NVRTC,
        "build.lock",
        "runtime-0123456789abcdef.lock",
        "notes.txt",
    ] {
        assert!(d.join(kept).exists(), "{kept} was removed");
    }
    assert!(!v["areas"].as_array().unwrap().contains(&"nvrtc".into()));
    // three models, the record, the target, the kernel and the scratch directory
    assert_eq!(v["removed_count"], 7);
    assert_eq!(v["freed_bytes"], POPULATED_BYTES - 7000 - 5);
    assert_eq!(v["refused"], Value::Null);

    let o = cache(&["cache", "clean", "--nvrtc"], d);
    ok(&o);
    assert!(stdout(&o).contains("removed 1 entries"), "{}", stdout(&o));
    assert!(!d.join(NVRTC).exists());
    // the install lock clean took stays, as every lock does
    assert!(d.join("nvrtc/install.lock").exists());
    assert!(d.join("notes.txt").exists());
}

#[test]
fn clean_picks_areas_and_tolerates_a_missing_cache() {
    let t = populated();
    let d = t.path();
    let o = cache(&["cache", "clean", "--models", "--json"], d);
    ok(&o);
    assert_eq!(json(&o)["areas"], serde_json::json!(["models"]));
    assert!(!d.join("models").exists() && !d.join("inputs").exists());
    assert!(d.join("targets").exists() && d.join("ptx").exists());

    let o = cache(&["cache", "clean", "--target"], d);
    ok(&o);
    assert!(!d.join("targets").exists() && d.join("ptx").exists());

    let o = cache(&["cache", "clean", "--all"], d);
    ok(&o);
    assert!(!d.join(NVRTC).exists() && !d.join("ptx").exists());
    assert!(d.join("build.lock").exists() && d.join("notes.txt").exists());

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
    assert_eq!(removed_names(&v), [OLD, MID, NEW]);
    for f in foreign {
        assert!(d.join(f).exists(), "prune removed {f}");
    }

    let o = cache(&["cache", "status", "--json"], d);
    ok(&o);
    let v = json(&o);
    assert_eq!(v["models"], 0);
    assert_eq!(area(&v, "other")["entries"], foreign.len() as u64 + 1);

    let o = cache(&["cache", "clean", "--all", "--json"], d);
    ok(&o);
    for f in foreign {
        assert!(d.join(f).exists(), "clean removed {f}");
    }
    assert!(!d.join(INPUT).exists() && !d.join(TARGET).exists() && !d.join(NVRTC).exists());

    // a cargo target directory, which cargo tags, is warpspec's old shared build directory
    file(d, "target/CACHEDIR.TAG", 10, 1);
    file(d, "target/release/runner", 10, 1);
    let o = cache(&["cache", "clean", "--target"], d);
    ok(&o);
    assert!(!d.join("target/release").exists());
}

/// Holding the in-use lock as a running check does keeps clean and prune from deleting
/// anything, and an NVRTC install in progress keeps nvrtc/ and its lock
#[test]
fn clean_and_prune_wait_for_processes_using_the_cache() {
    let t = populated();
    let d = t.path();
    let in_use = File::create(d.join("cache.lock")).unwrap();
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
        assert!(d.join("models").join(kept).exists());
    }
    // a dry run deletes nothing, so it needs no lock
    ok(&cache(
        &["cache", "prune", "--max-bytes", "0", "--dry-run"],
        d,
    ));
    drop(in_use);

    let install = File::create(d.join("nvrtc/install.lock")).unwrap();
    install.lock().unwrap();
    let o = cache(&["cache", "clean", "--all", "--json"], d);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    let v = json(&o);
    assert!(
        v["refused"].as_str().unwrap().contains("NVRTC install"),
        "{v}"
    );
    assert!(d.join(NVRTC).exists() && d.join("nvrtc/install.lock").exists());
    // the other areas were cleaned
    assert!(!d.join("models").exists());
    drop(install);

    let o = cache(&["cache", "clean", "--nvrtc"], d);
    ok(&o);
    assert!(!d.join(NVRTC).exists() && d.join("nvrtc/install.lock").exists());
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
    let lock = cache_dir.join("cache.lock");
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
    assert!(!cache_dir.join("models").exists());
}

/// A --cache-dir that exists as a file is refused by every subcommand, as status refuses it
#[test]
fn a_cache_dir_that_is_a_file_is_refused() {
    let t = tempfile::tempdir().unwrap();
    let f = file(t.path(), "plain-file", 3, 0);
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
    assert_eq!(v["cache"]["path"], t.path().to_str().unwrap());
    assert_eq!(v["cache"]["writable"], true);
    assert_eq!(v["cache"]["bytes"], POPULATED_BYTES);
    for key in ["ok", "backend", "device", "error"] {
        assert!(v["gpu"].get(key).is_some(), "gpu.{key} missing: {v}");
    }
    assert!(v["rust"]["note"].is_string());
    assert!(v["hints"].is_array());
    // the Metal probe on Apple silicon finds the GPU
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        assert_eq!(v["gpu"]["backend"], "metal", "{v}");
        assert_eq!(v["gpu"]["ok"], true, "{v}");
        assert!(
            v["gpu"]["device"].as_str().unwrap().starts_with("Apple"),
            "{v}"
        );
    }

    let o = doctor(generator(), false, t.path());
    ok(&o);
    let text = stdout(&o);
    assert!(text.contains("tla-gpu-gen"), "{text}");
    assert!(text.contains("Cranelift JIT"), "{text}");
    assert!(text.contains("ready: "), "{text}");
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
    let plain = file(t.path(), "plain", 1, 0);
    let mut broken: Vec<PathBuf> = vec![plain, t.path().join("plain/below")];
    #[cfg(unix)]
    {
        let link = t.path().join("dangling");
        std::os::unix::fs::symlink(t.path().join("gone"), &link).unwrap();
        broken.push(link);
    }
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
        assert_eq!(v["cache"]["writable"], false, "{v}");
        assert!(v["cache"]["error"].is_string(), "{v}");
    }
}
