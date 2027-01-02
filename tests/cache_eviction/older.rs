//! The locks of running processes and of older releases, and what those releases left

use super::{LOCK, check_cached, support::*};
use std::{
    fs::{self, File},
    path::PathBuf,
    time::Duration,
};

const DAY: Duration = Duration::from_secs(86_400);

fn check(cache: &Cache, args: &[&str]) {
    let args = [&["--cpu-backend", "jit"][..], args].concat();
    let (code, report) = check_cached(LOCK, &cache.root(), &args);
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(report["stats"]["distinct"], 20, "{report}");
    assert_eq!(report["stats"]["generated"], 49, "{report}");
}

fn lock(cache: &Cache, name: &str) -> File {
    let file = File::create(cache.put(name, "")).unwrap();
    file.lock_shared().unwrap();
    file
}

fn of(filled: &[(&str, PathBuf)], area: &str) -> Vec<PathBuf> {
    let mut paths = filled.to_vec();
    paths.retain(|(name, _)| *name == area);
    sorted(&paths)
}

/// Every release since the layout holds `v1/cache.lock` while it uses what is in the layout
#[test]
fn nothing_is_removed_while_a_process_uses_the_cache() {
    let cache = Cache::new();
    let filled = sorted(&cache.fill_layout());
    let running = lock(&cache, "v1/cache.lock");
    for args in [
        &["clean"][..],
        &["clean", "--all"],
        &["prune", "--max-bytes", "0"],
    ] {
        let (code, report) = cache.run(args);
        assert_eq!(code, Some(1), "{args:?}: {report}");
        assert!(report["refused"].is_string(), "{report}");
        assert_eq!(report["removed_count"], 0, "{report}");
    }
    // a dry run removes nothing, so it waits for nobody
    let planned = cache.ok(&["clean", "--all", "--dry-run"]);
    assert_eq!(paths(&planned["removed"]), filled);
    // nor does a check that wrote trim beside it, which the next one does
    check(&cache, &["--cache-max", "1"]);
    assert!(filled.iter().all(|path| path.exists()));
    drop(running);
    fs::remove_dir_all(cache.at("v1/code")).unwrap();
    check(&cache, &["--cache-max", "1"]);
    let left: Vec<_> = filled.iter().filter(|path| path.exists()).collect();
    assert_eq!(left, [&cache.at(NVRTC)]);
    assert!(cache.at("v1/cache.lock").exists());
}

#[test]
fn an_nvrtc_install_in_progress_keeps_only_nvrtc() {
    let cache = Cache::new();
    let filled = cache.fill_layout();
    let installing = lock(&cache, "nvrtc/install.lock");
    let (code, report) = cache.run(&["clean", "--all"]);
    assert_eq!(code, Some(1), "{report}");
    assert!(report["refused"].is_string(), "{report}");
    assert_eq!(report["remaining_count"], 1, "{report}");
    for (area, path) in &filled {
        assert_eq!(path.exists(), *area == "nvrtc", "{path:?}");
    }
    drop(installing);
    assert_eq!(cache.removed(&["clean", "--nvrtc"]), of(&filled, "nvrtc"));
    assert!(cache.at("nvrtc/install.lock").exists());
}

/// A release before the layout builds under locks directly in the cache directory, which say
/// nothing about the layout
#[test]
fn older_locks_keep_only_what_older_releases_wrote() {
    for name in [
        "build.lock",
        "cache.lock",
        "runtime-0123456789abcdef.lock",
        "code/write.lock",
    ] {
        let cache = Cache::new();
        let (layout, old) = (sorted(&cache.fill_layout()), sorted(&cache.fill_old()));
        let building = lock(&cache, name);
        let (code, report) = cache.run(&["clean", "--all"]);
        assert_eq!(code, Some(1), "{name}: {report}");
        assert!(report["refused"].is_string(), "{name}: {report}");
        assert_eq!(paths(&report["removed"]), layout, "{name}");
        assert_eq!(report["remaining_count"], old.len(), "{name}: {report}");
        assert!(old.iter().all(|path| path.exists()), "{name}");
        drop(building);
        let cleaned = cache.ok(&["clean", "--old"]);
        assert_eq!(cleaned["legacy_only"], true);
        assert_eq!(paths(&cleaned["removed"]), old, "{name}");
        assert!(cache.at(name).exists(), "{name} was removed");
    }
}

/// `prune` leaves what older releases wrote outside the layout unless asked for it
#[test]
fn prune_and_a_checks_trim_leave_fresh_old_entries() {
    let cache = Cache::new();
    let old = sorted(&cache.fill_old());
    check(&cache, &["--cache-max", "1"]);
    cache.ok(&["prune", "--max-bytes", "0"]);
    assert!(old.iter().all(|path| path.exists()));
    assert_eq!(cache.removed(&["prune", "--old", "--max-bytes", "0"]), old);
}

/// A check that wrote to the cache removes what releases before the layout wrote once nothing
/// has changed it for a week, and no such release is at work
#[test]
fn a_check_sweeps_old_entries_after_a_week() {
    let cache = Cache::new();
    let old = cache.fill_old();
    let nvrtc = cache.listed(NVRTC, &["lib/libnvrtc.so.12"]);
    let foreign = [
        cache.put("notes.txt", "mine"),
        cache.put("models/notes.txt", "mine"),
        cache.put(&format!("models/{}/Spec.tla", "c".repeat(20)), "mine"),
    ];
    age(&cache.root(), 30 * DAY);
    let fresh = &old[0].1;
    age(fresh, 6 * DAY);
    let swept: Vec<_> = old[1..].iter().map(|(_, path)| path.clone()).collect();
    let exist = || swept.iter().filter(|path| path.exists()).count();

    let status = cache.ok(&["status"]);
    assert_eq!(status["legacy_grace_days"], 7);
    let bytes = |key: &str| status[key].as_u64().unwrap();
    let in_fresh = area(&status, "legacy_areas", "models")["bytes"].as_u64();
    assert_eq!(
        bytes("legacy_bytes") - bytes("legacy_expired_bytes"),
        in_fresh.unwrap()
    );
    assert!(status["legacy_fresh_until"]["utc"].is_string(), "{status}");

    for name in ["cache.lock", "build.lock"] {
        let working = lock(&cache, name);
        check(&cache, &[]);
        assert_eq!(exist(), swept.len(), "{name}");
        drop(working);
        fs::remove_dir_all(cache.at("v1")).unwrap();
    }
    check(&cache, &["--no-cache"]);
    assert_eq!(exist(), swept.len(), "--no-cache");

    check(&cache, &[]);
    assert_eq!(exist(), 0);
    for kept in foreign.iter().chain([fresh, &nvrtc]) {
        assert!(kept.exists(), "{kept:?}");
    }
    let status = cache.ok(&["status"]);
    assert_eq!(status["legacy_expired_bytes"], 0, "{status}");
    assert_eq!(
        cache.removed(&["clean", "--old"]),
        std::slice::from_ref(fresh)
    );
    let status = cache.ok(&["status"]);
    assert_eq!(status["legacy_fresh_until"], serde_json::Value::Null);
}

/// A check reads all it needs from the cache under its locks and holds none while it runs, so a
/// clean in the middle of one takes nothing away from it
#[cfg(unix)]
#[test]
fn a_clean_beside_a_running_check_changes_no_answer() {
    use std::{process::Stdio, time::Instant};
    let cache = Cache::new();
    let (started, go) = (cache.outside("started"), cache.outside("go"));
    let spec = cache.outside("Gated.tla");
    // the postcondition runs once the search is done, so the JIT's image was mapped by then
    let text = format!(
        "---- MODULE Gated ----\nEXTENDS Naturals, IOUtils\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % 5\n\
         Post == IOExec(<<\"/bin/sh\", \"-c\", \"touch '{}'; while [ ! -e '{}' ]; do sleep 0.02; \
         done\">>).exitValue = 0\n====\n",
        started.display(),
        go.display()
    );
    fs::write(&spec, text).unwrap();
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    fs::write(spec.with_extension("cfg"), cfg).unwrap();
    for attempt in ["cold", "warm"] {
        let mut child = cache
            .command(&["check", "--cpu", "--cpu-backend", "jit", "--json"])
            .arg(&spec)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let start = Instant::now();
        while !started.exists() {
            assert!(start.elapsed() < Duration::from_secs(60), "{attempt}");
            assert!(child.try_wait().unwrap().is_none(), "{attempt} ended early");
            std::thread::sleep(Duration::from_millis(20));
        }
        if attempt == "warm" {
            cache.ok(&["clean", "--all"]);
            assert_eq!(cache.ok(&["status"])["managed_bytes"], 0);
        }
        fs::write(&go, "").unwrap();
        let out = child.wait_with_output().unwrap();
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{report}");
        assert_eq!(report["stats"]["distinct"], 5, "{report}");
        assert_eq!(report["stats"]["generated"], 6, "{report}");
        fs::remove_file(&started).unwrap();
        fs::remove_file(&go).unwrap();
    }
}
