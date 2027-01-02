//! `warpspec cache status`, and what `prune` and `clean` say they did

use super::support::*;
use serde_json::{Value, json};
use std::{
    fs,
    time::{Duration, SystemTime},
};

const DAY: Duration = Duration::from_secs(86_400);

fn text(cache: &Cache, args: &[&str]) -> String {
    let out = cache.command(&["cache"]).args(args).output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn a_missing_or_empty_cache_is_reported_and_not_created() {
    let cache = Cache::new();
    let status = cache.ok(&["status"]);
    assert_eq!(status["exists"], false);
    for count in ["total_bytes", "managed_bytes", "entries", "models"] {
        assert_eq!(status[count], 0, "{count}: {status}");
    }
    assert_eq!(status["oldest"], Value::Null);
    assert_eq!(status["newest"], Value::Null);
    assert_eq!(status["areas"], json!([]));
    assert_eq!(status["entry_list"], json!([]));
    assert!(text(&cache, &["status"]).contains("does not exist yet"));
    for args in [&["clean", "--all"][..], &["prune", "--max-bytes", "0"]] {
        let report = cache.ok(args);
        assert_eq!(report["exists"], false, "{report}");
        assert_eq!(report["removed_count"], 0, "{report}");
        assert_eq!(report["refused"], Value::Null, "{report}");
        assert!(text(&cache, args).contains("does not exist"));
    }
    assert!(!cache.root().exists());

    fs::create_dir(cache.root()).unwrap();
    let status = cache.ok(&["status"]);
    assert_eq!(status["exists"], true);
    assert_eq!(status["total_bytes"], 0);
    // with nothing to remove there is no layout to hold, so none is made
    assert_eq!(cache.ok(&["clean", "--all"])["removed_count"], 0);
    assert_eq!(fs::read_dir(cache.root()).unwrap().count(), 0);
}

fn size(path: &std::path::Path) -> u64 {
    if path.is_dir() {
        let children = fs::read_dir(path).unwrap();
        return children.map(|child| size(&child.unwrap().path())).sum();
    }
    path.metadata().unwrap().len()
}

#[test]
fn status_sums_each_area_and_names_every_entry() {
    let cache = Cache::new();
    let filled = cache.fill_layout();
    let old = cache.fill_old();
    let locks = ["v1/cache.lock", "v1/runtime-0123456789abcdef.lock"];
    for lock in locks {
        cache.put(lock, "");
    }
    let foreign = cache.put("v1/notes.txt", "mine!");
    age(&cache.root(), DAY);
    let of = |area: &str, list: &[(&str, std::path::PathBuf)]| -> u64 {
        let paths = list.iter().filter(|(name, _)| *name == area);
        paths.map(|(_, path)| size(path)).sum()
    };
    let oldest = &filled[0].1;
    age(oldest, 40 * DAY);
    let newest = &filled[2].1;
    age(newest, DAY / 2);

    let status = cache.ok(&["status"]);
    assert_eq!(status["cache_dir"], cache.root().to_str().unwrap());
    assert_eq!(status["layout_dir"], cache.at("v1").to_str().unwrap());
    assert_eq!(status["total_bytes"], size(&cache.root()));
    assert_eq!(
        status["entries"],
        filled.len() + old.len() + locks.len() + 1
    );
    assert_eq!(status["models"], 1);
    let managed = ["models", "code", "kernels"].map(|area| of(area, &filled));
    assert_eq!(status["managed_bytes"], managed.iter().sum::<u64>());
    assert_eq!(status["nvrtc_bytes"], of("nvrtc", &filled));
    // the default limit leaves the cargo build directories out
    assert_eq!(
        status["non_evicted_bytes"],
        of("nvrtc", &filled) + of("build", &filled) + 5
    );
    let legacy: u64 = old.iter().map(|(_, path)| size(path)).sum();
    assert_eq!(status["legacy_bytes"], legacy);
    let parts = ["managed_bytes", "non_evicted_bytes", "legacy_bytes"];
    let parts = parts.map(|part| status[part].as_u64().unwrap());
    assert_eq!(status["total_bytes"], parts.iter().sum::<u64>());

    for (name, managed, dirs) in [
        ("models", true, json!(["models"])),
        ("code", true, json!(["code"])),
        ("kernels", true, json!(["cuda", "ptx"])),
        ("build", false, json!(["targets"])),
        ("nvrtc", false, json!(["nvrtc"])),
    ] {
        let found = area(&status, "areas", name);
        assert_eq!(found["managed"], managed, "{found}");
        assert_eq!(found["dirs"], dirs, "{found}");
        assert_eq!(found["bytes"], of(name, &filled), "{found}");
        let count = filled.iter().filter(|(area, _)| *area == name).count();
        assert_eq!(found["entries"], count, "{found}");
    }
    let held = area(&status, "areas", "locks");
    assert_eq!(held["dirs"], json!(["cache.lock", "runtime-*.lock"]));
    assert_eq!(held["entries"], 2);
    assert_eq!(held["managed"], false);
    assert_eq!(area(&status, "areas", "other")["bytes"], 5);
    for (name, _) in &old {
        let found = area(&status, "legacy_areas", name);
        assert_eq!(found["managed"], false, "{found}");
        assert_eq!(found["bytes"], of(name, &old), "{found}");
    }

    let mut expected = sorted(&filled);
    expected.extend(sorted(&old));
    expected.extend(locks.map(|lock| cache.at(lock)));
    expected.push(foreign);
    expected.sort();
    assert_eq!(paths(&status["entry_list"]), expected);
    for entry in status["entry_list"].as_array().unwrap() {
        let path = std::path::Path::new(entry["path"].as_str().unwrap());
        assert_eq!(entry["bytes"], size(path), "{entry}");
        assert_eq!(entry["old"], old.iter().any(|(_, p)| p == path), "{entry}");
        assert!(entry["last_used"]["unix"].is_u64(), "{entry}");
    }

    let now = SystemTime::now()
        .duration_since(SystemTime::UNIX_EPOCH)
        .unwrap();
    for (stamp, age) in [("oldest", 40 * DAY), ("newest", DAY / 2)] {
        let at = status[stamp]["unix"].as_u64().unwrap();
        assert!(at.abs_diff((now - age).as_secs()) < 60, "{stamp}: {status}");
        assert!(status[stamp]["utc"].as_str().unwrap().ends_with('Z'));
    }

    // one line per area, not per entry
    let shown = text(&cache, &["status"]);
    assert!(!shown.contains(&"a".repeat(64)), "{shown}");
    assert!(shown.lines().count() < 30, "{shown}");
}

#[test]
fn status_shows_the_limits_in_force() {
    let cache = Cache::new();
    fs::create_dir(cache.root()).unwrap();
    let status = |vars: &[(&str, &str)]| {
        let mut command = cache.command(&["cache", "status", "--json"]);
        command.envs(vars.iter().copied());
        let (code, status) = report(&mut command);
        assert_eq!(code, Some(0), "{status}");
        status
    };
    let (total, code) = ("WARPSPEC_CACHE_MAX", "WARPSPEC_CODE_CACHE_MAX");
    let found = status(&[]);
    assert_eq!(found["max_bytes"], 128 << 20);
    assert_eq!(found["cap"], json!({"mode": "bounded", "bytes": 128 << 20}));
    assert_eq!(found["code_max_bytes"], 128 << 20);
    assert!(found.get("code_cap").is_none(), "{found}");

    let found = status(&[(total, "unlimited"), (code, "3M")]);
    assert_eq!(found["max_bytes"], Value::Null);
    assert_eq!(found["cap"], json!({"mode": "unlimited"}));
    assert_eq!(found["code_max_bytes"], 3 << 20);
    assert_eq!(
        found["code_cap"],
        json!({"mode": "bounded", "bytes": 3 << 20})
    );

    let found = status(&[(total, "5Q")]);
    assert_eq!(found["cap"]["mode"], "invalid");
    let error = found["cap"]["error"].as_str().unwrap();
    assert!(error.contains(total), "{error}");
    assert_eq!(found["max_bytes"], Value::Null);
}

/// A limit the user sets covers the cargo build directories too, and status says so
#[test]
fn an_explicit_limit_counts_the_build_directories() {
    let cache = Cache::new();
    let filled = cache.fill_layout();
    let build = &filled.iter().find(|(area, _)| *area == "build").unwrap().1;
    let status = |limit: Option<&str>| {
        let mut command = cache.command(&["cache", "status", "--json"]);
        command.envs(limit.map(|limit| ("WARPSPEC_CACHE_MAX", limit)));
        report(&mut command).1
    };
    let (default, explicit) = (status(None), status(Some("128M")));
    assert_eq!(area(&default, "areas", "build")["managed"], false);
    assert_eq!(area(&explicit, "areas", "build")["managed"], true);
    let managed = |status: &Value| status["managed_bytes"].as_u64().unwrap();
    assert_eq!(managed(&explicit), managed(&default) + size(build));
}

#[test]
fn a_cache_directory_that_is_no_directory_is_refused() {
    let cache = Cache::new();
    fs::write(cache.root(), "mine").unwrap();
    let refused = || {
        for args in [
            &["status"][..],
            &["clean"],
            &["clean", "--all", "--dry-run"],
            &["prune", "--max-bytes", "0"],
        ] {
            let (code, report) = cache.run(args);
            assert_eq!(code, Some(1), "{args:?}: {report}");
            assert!(report["error"].is_string(), "{args:?}: {report}");
        }
    };
    refused();
    assert_eq!(fs::read(cache.root()).unwrap(), b"mine");
    #[cfg(unix)]
    {
        fs::remove_file(cache.root()).unwrap();
        std::os::unix::fs::symlink("nowhere", cache.root()).unwrap();
        refused();
        assert!(!cache.outside("nowhere").exists());
    }
}

/// A cache path that is not UTF-8 is reported with its bytes replaced
#[cfg(unix)]
#[test]
fn a_cache_directory_that_is_not_utf8_is_reported() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let cache = Cache::new();
    let root = cache.outside("").join(OsStr::from_bytes(b"cache-\xff"));
    let run = |args: &[&str]| {
        let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
        command.args(args).env("WARPSPEC_CACHE_DIR", &root);
        command
    };
    let status = || report(&mut run(&["cache", "status", "--json"]));
    let named = |report: &Value, key: &str| {
        let path = report[key].as_str().unwrap();
        assert!(path.contains("cache-\u{fffd}"), "{report}");
    };
    let (code, missing) = status();
    assert_eq!(code, Some(0), "{missing}");
    named(&missing, "cache_dir");
    let (code, doctor) = report(&mut run(&["doctor", "--json"]));
    assert_eq!(code, Some(0), "{doctor}");
    named(&doctor["cache"], "path");

    // a file system that only takes UTF-8 names, such as APFS, cannot hold it
    if fs::create_dir_all(root.join("v1/code")).is_err() {
        return;
    }
    let file = format!("v1/code/{}.wscode", "a".repeat(64));
    fs::write(root.join(&file), image()).unwrap();
    let (code, found) = status();
    assert_eq!(code, Some(0), "{found}");
    assert_eq!(area(&found, "areas", "code")["entries"], 1);
    let shown = run(&["cache", "status"]).output().unwrap();
    assert_eq!(shown.status.code(), Some(0), "{shown:?}");
    let (code, cleaned) = report(&mut run(&["cache", "clean", "--json"]));
    assert_eq!(code, Some(0), "{cleaned}");
    assert_eq!(cleaned["removed_count"], 1);
    assert!(!root.join(&file).exists());
}

/// What a command cannot read fails it, rather than being reported as empty
#[cfg(unix)]
#[test]
fn an_unreadable_layout_or_area_is_an_error() {
    use std::os::unix::fs::PermissionsExt;
    let cache = Cache::new();
    let image = cache.put(&format!("v1/code/{}.wscode", "a".repeat(64)), image());
    let allow = |path: &std::path::Path, mode| {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    };
    for blocked in [cache.at("v1"), cache.at("v1/code")] {
        allow(&blocked, 0o000);
        // a superuser reads through any mode
        let reads = fs::read_dir(&blocked).is_ok();
        let found: Vec<_> = [
            &["status"][..],
            &["clean", "--code"],
            &["prune", "--max-bytes", "0"],
            &["prune", "--max-bytes", "0", "--dry-run"],
        ]
        .map(|args| (args, cache.run(args)))
        .into();
        allow(&blocked, 0o755);
        if reads {
            return;
        }
        for (args, (code, report)) in found {
            assert_eq!(code, Some(1), "{blocked:?} {args:?}: {report}");
            assert!(report["error"].is_string(), "{args:?}: {report}");
        }
        assert!(image.exists(), "{blocked:?}");
    }
}
