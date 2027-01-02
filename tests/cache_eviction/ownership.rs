//! The cache directory may hold files warpspec did not write, and no command may lose one

use super::{LOCK, check_cached, support::*};
use std::{fs, path::PathBuf, time::Duration};

/// A check whose writes make it trim the cache to one byte
fn trimming_check(cache: &Cache) {
    let args = ["--cpu-backend", "jit", "--cache-max", "1"];
    let (code, report) = check_cached(LOCK, &cache.root(), &args);
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(report["stats"]["distinct"], 20, "{report}");
    assert_eq!(report["stats"]["generated"], 49, "{report}");
}

/// Runs every command that removes entries, and checks that each of `kept` is as it was
fn survive_every_cleanup(cache: &Cache, kept: &[PathBuf]) {
    let held = || {
        let all = cache.snapshot();
        let mut held = all
            .into_iter()
            .filter(|(path, _)| kept.iter().any(|k| path.starts_with(k)))
            .collect::<Vec<_>>();
        held.sort();
        held
    };
    let before = held();
    assert!(before.len() >= kept.len(), "{before:?}");
    for args in [
        &["prune", "--max-bytes", "0"][..],
        &["prune", "--all", "--max-bytes", "0"],
        &["prune", "--all", "--max-age", "0"],
        &["clean"],
        &["clean", "--old"],
        &["clean", "--all"],
    ] {
        let removed = cache.removed(args);
        for path in kept {
            let gone = removed
                .iter()
                .any(|r| r.starts_with(path) || path.starts_with(r));
            assert!(!gone, "{args:?} removed {path:?}");
        }
        assert_eq!(held(), before, "{args:?}");
    }
    trimming_check(cache);
    assert_eq!(held(), before, "a check's trim");
}

/// Files with the names of entries, staged files and records, and none of the headers
#[test]
fn files_named_as_entries_without_their_headers_are_never_removed() {
    let cache = Cache::new();
    let (key, short, digest) = ("c".repeat(64), "c".repeat(20), "c".repeat(32));
    let mut foreign = vec![];
    for name in [
        format!("code/{key}.wscode"),
        format!("code/{key}.wscode.partial-1-0"),
        format!("meta/{key}.wsmeta"),
        format!("warm/{key}.wswarm"),
        format!("ptx/{key}.ptx"),
        format!("ptx/{short}.cubin"),
        format!("ptx/{key}.ptx.partial-1-0"),
        format!("cuda/{key}.cubin"),
        format!("cuda/{key}.cubin.partial-1-0"),
        format!("inputs/{key}.json"),
        format!("digests/{digest}"),
    ] {
        foreign.push(cache.put(&format!("v1/{name}"), "my own notes"));
        foreign.push(cache.put(&name, "my own notes"));
    }
    // another release's format, and a file too short to have a header
    foreign.push(cache.put(&format!("v1/code/{}.wscode", "d".repeat(64)), "WSCODE9\n"));
    foreign.push(cache.put(&format!("v1/meta/{}.wsmeta", "d".repeat(64)), ""));
    // names warpspec gives nothing, the entries' headers notwithstanding
    for name in ["notes.wscode", "CCCC.wscode", "notes", "image.partial-1-0"] {
        foreign.push(cache.put(&format!("v1/code/{name}"), image()));
    }
    for name in ["mine.txt", "v1/mine.txt", "v1/mine/notes", "nvrtc/mine"] {
        foreign.push(cache.put(name, "my own notes"));
    }
    let status = cache.ok(&["status"]);
    assert_eq!(status["managed_bytes"], 0, "{status}");
    assert_eq!(status["legacy_bytes"], 0, "{status}");
    let other = area(&status, "areas", "other");
    assert_eq!(other["managed"], false);
    assert_eq!(other["entries"], foreign.len());
    assert_eq!(other["bytes"], status["total_bytes"]);
    survive_every_cleanup(&cache, &foreign);
}

/// One file warpspec does not know keeps the whole directory, however it is marked. Without it
/// the directory is removed
#[test]
fn a_directory_with_an_unknown_file_is_kept_until_the_file_is_gone() {
    let cache = Cache::new();
    let mut filled = cache.fill_layout();
    filled.extend(cache.fill_old());
    filled.push((
        "runtime",
        cache.listed(&format!("v1/bundled/{OTHER_BUILD}"), &["Naturals.tla"]),
    ));
    let dirs: Vec<PathBuf> = filled
        .into_iter()
        .map(|(_, path)| path)
        .filter(|path| path.is_dir())
        .collect();
    assert_eq!(dirs.len(), 8);
    let strays: Vec<_> = dirs.iter().map(|dir| dir.join("thesis.txt")).collect();
    for stray in &strays {
        fs::write(stray, "my own notes").unwrap();
    }
    let status = cache.ok(&["status"]);
    let listed = status["entry_list"].as_array().unwrap();
    for dir in &dirs {
        let found = listed.iter().find(|e| e["path"] == dir.to_str().unwrap());
        let found = found.unwrap_or_else(|| panic!("{dir:?} is not listed: {status}"));
        assert_eq!(found["area"], "other", "{found}");
        assert_eq!(found["old"], false, "{found}");
    }
    survive_every_cleanup(&cache, &dirs);

    for stray in strays {
        fs::remove_file(stray).unwrap();
    }
    let mut expected = dirs.clone();
    expected.sort();
    assert_eq!(cache.removed(&["clean", "--all"]), expected);
    assert!(dirs.iter().all(|dir| !dir.exists()));
}

/// A Rust project whose directory is the cache keeps its own build
#[test]
fn another_projects_build_directory_is_never_taken() {
    for (file, mine) in [
        // a build without warpspec's runner, one with something beside it, one of a project
        ("target/release/my-app", "target"),
        ("target/release/deps/my notes.txt", "target"),
        ("Cargo.toml", "target"),
    ] {
        let cache = Cache::new();
        cache.put("target/CACHEDIR.TAG", "x");
        if file != "target/release/my-app" {
            cache.put(&format!("target/release/{RUNNER}"), "x");
        }
        cache.put(file, "x");
        survive_every_cleanup(&cache, &[cache.at(mine)]);
    }
}

/// An NVRTC directory is an install only with a manifest that lists what is in it
#[test]
fn only_nvrtc_installs_their_manifest_describes_are_cleaned() {
    let cache = Cache::new();
    let whole = cache.listed(NVRTC, &["lib/libnvrtc.so.12"]);
    let replaced = cache.at("nvrtc/.12.8.90-linux-x86_64.replaced");
    fs::rename(
        cache.listed("nvrtc/12.8.90-linux-x86_64", &["lib/libnvrtc.so.12"]),
        &replaced,
    )
    .unwrap();
    let edited = cache.listed("nvrtc/12.7.1-linux-x86_64", &["lib/libnvrtc.so.12"]);
    fs::write(edited.join("lib/libnvrtc.so.12"), "y").unwrap();
    let copied = cache.at("nvrtc/12.6.1-linux-x86_64");
    fs::create_dir(&copied).unwrap();
    fs::copy(
        whole.join(".warpspec-nvrtc"),
        copied.join(".warpspec-nvrtc"),
    )
    .unwrap();
    cache.put("nvrtc/12.5.1-linux-x86_64/lib/libnvrtc.so.12", "x");
    let unstamped = cache.at("nvrtc/12.5.1-linux-x86_64");

    // no limit counts an install, and only --nvrtc or --all names one
    assert_eq!(cache.removed(&["clean"]), [] as [PathBuf; 0]);
    assert_eq!(
        cache.removed(&["prune", "--max-bytes", "0"]),
        [] as [PathBuf; 0]
    );
    trimming_check(&cache);
    assert!(whole.exists() && replaced.exists());
    let removed = cache.removed(&["clean", "--nvrtc"]);
    assert_eq!(removed, [replaced, whole]);
    survive_every_cleanup(&cache, &[edited, copied, unstamped]);
}

/// A check that needs a name somebody else's file has answers without the cache
#[test]
fn a_check_never_replaces_a_foreign_file_it_needs_the_name_of() {
    let cache = Cache::new();
    let jit = ["--cpu-backend", "jit"];
    let (code, cold) = check_cached(LOCK, &cache.root(), &jit);
    assert_eq!(code, Some(0), "{cold}");
    let key = cold["cache"]["key"].as_str().unwrap().to_owned();
    let warm = fs::read_dir(cache.at("v1/warm")).unwrap().next().unwrap();
    let files = [
        cache.at(&format!("v1/code/{key}.wscode")),
        cache.at(&format!("v1/meta/{key}.wsmeta")),
        warm.unwrap().path(),
    ];
    for file in &files {
        assert!(file.is_file(), "{file:?}");
        fs::write(file, "my own notes").unwrap();
    }
    let before = cache.snapshot();
    for attempt in 0..2 {
        let (code, report) = check_cached(LOCK, &cache.root(), &jit);
        assert_eq!(code, Some(0), "{attempt}: {report}");
        assert_eq!(report["cpu_backend"], "jit", "{report}");
        assert_eq!(report["stats"]["distinct"], 20, "{report}");
        assert_eq!(report["stats"]["generated"], 49, "{report}");
        assert_ne!(report["cache"]["hit"], true, "{attempt}: {report}");
        for file in &files {
            assert_eq!(fs::read(file).unwrap(), b"my own notes", "{attempt}");
        }
    }
    // no staged file is left beside them either
    assert_eq!(cache.snapshot().len(), before.len());

    // one with the header is warpspec's own, damaged, and is written again
    fs::write(&files[0], image()).unwrap();
    for file in &files[1..] {
        fs::remove_file(file).unwrap();
    }
    for hit in [false, true] {
        let (code, report) = check_cached(LOCK, &cache.root(), &jit);
        assert_eq!(code, Some(0), "{report}");
        assert_eq!(report["cache"]["hit"], hit, "{report}");
    }
}

/// A symlink is never warpspec's: none is followed, read through or removed, in the place of a
/// directory, an entry, or a file in one
#[cfg(unix)]
#[test]
fn symlinks_are_never_followed_or_removed() {
    use std::os::unix::fs::symlink;
    let cache = Cache::new();
    let key = "e".repeat(64);
    let hour = Duration::from_secs(7200);

    // whole areas, whose files outside look like entries
    let areas = cache.outside("areas");
    fs::create_dir_all(areas.join(&key)).unwrap();
    fs::write(areas.join(format!("{key}.wsmeta")), b"WSMETA\0\n").unwrap();
    fs::write(areas.join(format!("{key}.cubin")), cubin()).unwrap();
    fs::write(
        areas.join(&key).join(".warpspec-model"),
        format!("warpspec-model\n{key}\n"),
    )
    .unwrap();
    fs::write(areas.join("install.lock"), "mine").unwrap();
    age(&areas, hour);
    fs::create_dir_all(cache.at("v1")).unwrap();
    let mut links = vec![];
    for name in ["v1/models", "v1/meta", "v1/cuda", "models", "ptx", "nvrtc"] {
        symlink(&areas, cache.at(name)).unwrap();
        links.push(cache.at(name));
    }

    // entries: a file, a directory, and a file in a marked directory
    let outside = cache.outside("image");
    fs::write(&outside, image()).unwrap();
    age(&outside, hour);
    for name in ["v1/code", "v1/targets", "v1/ptx"] {
        fs::create_dir(cache.at(name)).unwrap();
    }
    for name in [
        format!("v1/code/{key}.wscode"),
        format!("v1/code/{key}.wscode.partial-1-0"),
        format!("v1/ptx/{key}.ptx"),
    ] {
        symlink(&outside, cache.at(&name)).unwrap();
        links.push(cache.at(&name));
    }
    let build = cache.marked(&format!("v1/targets/{}", build_hash()));
    symlink(&areas, build.join("target")).unwrap();
    links.push(build);
    links.extend([areas, outside]);

    let status = cache.ok(&["status"]);
    assert_eq!(status["managed_bytes"], 0, "{status}");
    survive_every_cleanup(&cache, &links);
}

/// A module a check loads from inside the cache, beside what an old release built there, is the
/// module it checks: without it the next one on the path would turn the violation into a pass
#[test]
fn a_module_in_an_old_build_directory_is_the_one_a_check_loads() {
    for old in ["v1/target", "target"] {
        let cache = Cache::new();
        cache.put(&format!("{old}/CACHEDIR.TAG"), "x");
        cache.put(&format!("{old}/release/tla-gpu-host"), "x");
        let limits = |bound| format!("---- MODULE Limits ----\nBound == {bound}\n====\n");
        let inside = cache.put(&format!("{old}/release/Limits.tla"), limits(1));
        let fallback = cache.outside("fallback");
        fs::create_dir(&fallback).unwrap();
        fs::write(fallback.join("Limits.tla"), limits(4)).unwrap();
        let spec = cache.outside("Mixed.tla");
        let text = "---- MODULE Mixed ----\nEXTENDS Naturals, Limits\nVARIABLE x\n\
                    Init == x = 0\nNext == x' = (x + 1) % 4\nInv == x < Bound\n====\n";
        fs::write(&spec, text).unwrap();
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        fs::write(spec.with_extension("cfg"), cfg).unwrap();
        for max in ["128M", "1", "0"] {
            let (code, report) = report(
                cache
                    .command(&["check", "--cpu", "--json", "--cache-max", max])
                    .arg(&spec)
                    .arg("--lib")
                    .arg(inside.parent().unwrap())
                    .arg("--lib")
                    .arg(&fallback),
            );
            assert_eq!(code, Some(12), "{max}: {report}");
            assert_eq!(report["violation"]["property"], "Inv", "{report}");
            assert_eq!(report["trace"].as_array().unwrap().len(), 2, "{report}");
            assert!(inside.exists(), "{max}");
        }
    }
}
