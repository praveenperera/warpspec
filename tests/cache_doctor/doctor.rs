//! What `warpspec doctor` reports, and what fails it

use super::support::*;
use serde_json::{Value, json};
use std::{fs, path::Path};

fn doctor(cache: &Cache) -> (Option<i32>, Value) {
    report(
        cache
            .command(&["doctor", "--json"])
            .env("WARPSPEC_NO_GPU", "1"),
    )
}

/// The error of the cache check, which alone fails the doctor here
fn cache_error(cache: &Cache) -> String {
    let (code, report) = doctor(cache);
    assert_eq!(code, Some(1), "{report}");
    assert_eq!(report["ok"], false, "{report}");
    assert_eq!(report["cache"]["ok"], false, "{report}");
    assert_eq!(report["cache"]["writable"], false, "{report}");
    assert!(!report["hints"].as_array().unwrap().is_empty(), "{report}");
    report["cache"]["error"].as_str().unwrap().to_owned()
}

#[test]
fn a_ready_machine_is_described_in_full() {
    let cache = Cache::new();
    cache.fill_layout();
    let old = cache.fill_old();
    // both are damaged images of warpspec's, and the one outside the layout is never read
    let corrupt = cache.at(&format!("v1/code/{}.wscode", "a".repeat(64)));
    let (code, report) = doctor(&cache);
    assert_eq!(code, Some(1), "{report}");
    let named = json!([corrupt.to_str().unwrap()]);
    assert_eq!(report["cache"]["corrupt"], named);
    assert_eq!(report["cache"]["writable"], true);
    assert_eq!(report["cache"]["error"], Value::Null);
    fs::remove_file(corrupt).unwrap();

    let before = cache.snapshot();
    let (code, report) = doctor(&cache);
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(cache.snapshot(), before, "doctor changed the cache");
    assert_eq!(report["ok"], true);
    assert_eq!(report["warpspec"]["version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(
        Path::new(report["warpspec"]["path"].as_str().unwrap()).file_stem(),
        Path::new(env!("CARGO_BIN_EXE_warpspec")).file_stem()
    );
    assert_eq!(report["generator"]["ok"], true);
    assert_eq!(report["generator"]["builtin"], true);
    assert_eq!(report["generator"]["version"], env!("CARGO_PKG_VERSION"));
    assert_eq!(report["generator"]["path"], report["warpspec"]["path"]);
    assert_eq!(report["generator"]["error"], Value::Null);
    assert_eq!(report["runtime"]["embedded"], true);
    assert_eq!(report["runtime"]["error"], Value::Null);
    let cpu = &report["cpu"];
    assert_eq!(cpu["arch"], std::env::consts::ARCH);
    assert_eq!(cpu["os"], std::env::consts::OS);
    assert!(cpu["cores"].as_u64().unwrap() >= 1);
    assert_eq!(cpu["cranelift"]["ok"], true);
    assert_eq!(cpu["cranelift"]["error"], Value::Null);
    // the triple alone, without Cranelift's settings
    let target = cpu["cranelift"]["target"].as_str().unwrap();
    assert!(target.contains('-') && !target.contains(' '), "{target}");
    assert!(report["rust"]["note"].is_string());

    let status = cache.ok(&["status"]);
    let found = &report["cache"];
    assert_eq!(found["ok"], true);
    assert_eq!(found["path"], cache.root().to_str().unwrap());
    assert_eq!(found["exists"], true);
    assert_eq!(found["writable"], true);
    assert_eq!(found["bytes"], status["total_bytes"]);
    assert_eq!(found["legacy_bytes"], status["legacy_bytes"]);
    assert_eq!(found["other_target"], json!([]));
    assert!(!old.is_empty());
    assert_eq!(report["hints"].as_array().unwrap().len(), 1, "{report}");

    let out = cache.command(&["doctor"]).output().unwrap();
    let text = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.lines().last().unwrap().starts_with("ready"), "{text}");
}

/// Why there is no GPU is part of the report and never fails it
#[test]
fn a_machine_without_a_gpu_is_ready() {
    let cache = Cache::new();
    let (code, found) = doctor(&cache);
    assert_eq!(code, Some(0), "{found}");
    assert_eq!(
        found["gpu"],
        json!({
            "ok": false,
            "backend": "none",
            "device": null,
            "arch": null,
            "driver": null,
            "nvrtc": null,
            "error": "WARPSPEC_NO_GPU is set",
        })
    );
    assert!(!cache.root().exists(), "doctor created the cache");

    // a driver library that is not one is no GPU either, and is reported
    let library = cache.outside("libcuda");
    fs::write(&library, "not a library").unwrap();
    let mut command = cache.command(&["doctor", "--json"]);
    command
        .env_remove("WARPSPEC_NO_GPU")
        .env("WARPSPEC_LIBCUDA", &library);
    let (code, found) = report(&mut command);
    assert_eq!(code, Some(0), "{found}");
    for key in [
        "ok", "backend", "device", "arch", "driver", "nvrtc", "error",
    ] {
        assert!(found["gpu"].get(key).is_some(), "gpu.{key}: {found}");
    }
    if cfg!(not(target_os = "macos")) {
        assert_eq!(found["gpu"]["backend"], "none", "{found}");
        assert!(found["gpu"]["error"].is_string(), "{found}");
    }
}

/// Named for Metal, so CI skips it on a runner whose virtual GPU the Metal backend refuses
#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn doctor_finds_the_metal_gpu_on_apple_silicon() {
    let cache = Cache::new();
    let (code, found) = report(
        cache
            .command(&["doctor", "--json"])
            .env_remove("WARPSPEC_NO_GPU"),
    );
    assert_eq!(code, Some(0), "{found}");
    assert_eq!(found["gpu"]["backend"], "metal", "{found}");
    assert_eq!(found["gpu"]["ok"], true, "{found}");
    let device = found["gpu"]["device"].as_str().unwrap();
    assert!(device.starts_with("Apple"), "{found}");
}

#[test]
fn a_cache_that_cannot_exist_fails_the_doctor() {
    let cache = Cache::new();
    fs::write(cache.root(), "mine").unwrap();
    cache_error(&cache);
    // one below a file
    let below = cache.at("below");
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
    let (code, found) = report(command.args(["doctor", "--json", "--cache-dir"]).arg(below));
    assert_eq!(code, Some(1), "{found}");
    assert_eq!(found["cache"]["writable"], false, "{found}");
    #[cfg(unix)]
    {
        fs::remove_file(cache.root()).unwrap();
        std::os::unix::fs::symlink("nowhere", cache.root()).unwrap();
        cache_error(&cache);
    }
}

#[test]
fn an_invalid_limit_fails_the_doctor_and_names_the_variable() {
    let cache = Cache::new();
    for (name, value) in [
        ("WARPSPEC_CACHE_MAX", "bad"),
        ("WARPSPEC_CODE_CACHE_MAX", "5Q"),
    ] {
        let mut command = cache.command(&["doctor", "--json"]);
        let (code, found) = report(command.env(name, value));
        assert_eq!(code, Some(1), "{found}");
        assert_eq!(found["ok"], false, "{found}");
        assert_eq!(found["cache"]["ok"], false, "{found}");
        assert_eq!(found["cache"]["writable"], true, "{found}");
        let error = found["cache"]["error"].as_str().unwrap();
        assert!(error.contains(name), "{error}");
        let hints = found["hints"].as_array().unwrap();
        let named = hints.iter().any(|h| h.as_str().unwrap().contains(name));
        assert!(named, "{found}");

        let mut command = cache.command(&["doctor"]);
        let out = command.env(name, value).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{out:?}");
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(text.contains("[FAIL] cache"), "{text}");
        assert!(
            text.lines().last().unwrap().starts_with("not ready"),
            "{text}"
        );
    }
}

/// The directories and locks a check opens, which it opens without following a symlink
const AREAS: [&str; 7] = ["code", "meta", "warm", "models", "targets", "ptx", "cuda"];
const LOCKS: [&str; 3] = ["cache.lock", "publish.lock", "targets.lock"];

#[test]
fn a_layout_part_of_the_wrong_kind_fails_the_doctor() {
    let fails = |make: &dyn Fn(&Cache) -> std::path::PathBuf| {
        let cache = Cache::new();
        fs::create_dir(cache.root()).unwrap();
        let path = make(&cache);
        let error = cache_error(&cache);
        assert!(error.contains(path.to_str().unwrap()), "{error}");
    };
    fails(&|cache| cache.put("v1", "a file"));
    for area in AREAS {
        fails(&|cache| cache.put(&format!("v1/{area}"), "a file"));
    }
    for lock in LOCKS {
        fails(&|cache| {
            let path = cache.at("v1").join(lock);
            fs::create_dir_all(&path).unwrap();
            path
        });
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let areas = AREAS.iter().chain(&LOCKS).map(|name| format!("v1/{name}"));
        for name in areas.chain(["v1".to_owned()]) {
            fails(&|cache| {
                // one to a directory or file that works
                let real = cache.outside("real");
                if name.ends_with(".lock") {
                    fs::write(&real, "").unwrap();
                } else {
                    fs::create_dir(&real).unwrap();
                }
                let path = cache.at(&name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                symlink(real, &path).unwrap();
                path
            });
        }
    }
}

#[cfg(unix)]
#[test]
fn a_read_only_layout_part_fails_the_doctor_until_it_is_writable() {
    use std::os::unix::fs::PermissionsExt;
    let cache = Cache::new();
    let allow = |path: &Path, mode| {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).unwrap();
    };
    for area in AREAS {
        fs::create_dir_all(cache.at("v1").join(area)).unwrap();
    }
    for lock in LOCKS {
        cache.put(&format!("v1/{lock}"), "");
    }
    for name in AREAS.iter().chain(&LOCKS).chain([&""]) {
        let path = cache.at("v1").join(name);
        let (blocked, open) = if name.ends_with(".lock") {
            (0o444, 0o644)
        } else {
            (0o555, 0o755)
        };
        allow(&path, blocked);
        // a superuser writes through any mode
        let writes = if path.is_dir() {
            fs::write(path.join("probe"), "").is_ok()
        } else {
            fs::File::options().write(true).open(&path).is_ok()
        };
        let found = (!writes).then(|| cache_error(&cache));
        allow(&path, open);
        let Some(error) = found else { return };
        assert!(
            error.contains(path.to_str().unwrap().trim_end_matches('/')),
            "{error}"
        );
        assert_eq!(doctor(&cache).0, Some(0), "{name}");
    }
}
