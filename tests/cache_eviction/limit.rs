//! Which entries the size limit removes and when, and what `prune` selects

use super::{check_cached, harness, support::*};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Stdio,
    time::Duration,
};

const HOUR: Duration = Duration::from_secs(3600);
const DAY: Duration = Duration::from_secs(86_400);
const JIT: [&str; 2] = ["--cpu-backend", "jit"];

/// A model of `n` states in a directory beside the cache, with its configuration
fn model(cache: &Cache, name: &str, n: u64) -> String {
    let spec = cache.outside(&format!("{name}.tla"));
    let text = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\n\
         Next == x' = (x + 1) % {n}\n====\n"
    );
    fs::write(&spec, text).unwrap();
    fs::write(spec.with_extension("cfg"), "INIT Init\nNEXT Next\n").unwrap();
    spec.to_str().unwrap().to_owned()
}

/// A passing JIT check of `n` states that says whether its image came from the cache
fn check(cache: &Cache, spec: &str, n: u64, args: &[&str]) -> bool {
    let (code, report) = check_cached(spec, &cache.root(), &[&JIT[..], args].concat());
    assert_eq!(code, Some(0), "{report}");
    assert_eq!(report["cpu_backend"], "jit", "{report}");
    assert_eq!(report["stats"]["distinct"], n, "{report}");
    assert_eq!(report["stats"]["generated"], n + 1, "{report}");
    report["cache"]["hit"] == true
}

/// A file of `len` bytes that take no disk, used this long ago
fn sparse(cache: &Cache, path: &str, len: u64, ago: Duration) {
    let path = cache.put(path, "");
    fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_len(len)
        .unwrap();
    age(&path, ago);
}

/// A model directory of `len` bytes and its marker, used this long ago
fn runner(cache: &Cache, digit: &str, len: u64, ago: Duration) -> PathBuf {
    let dir = format!("v1/models/{}", digit.repeat(64));
    let path = cache.marked(&dir);
    sparse(cache, &format!("{dir}/runner"), len, ago);
    age(&path, ago);
    path
}

fn exist<'p>(paths: impl IntoIterator<Item = &'p PathBuf>) -> Vec<bool> {
    paths.into_iter().map(|path| path.exists()).collect()
}

#[test]
fn the_default_limit_holds_for_what_a_check_leaves_and_spares_nvrtc() {
    let cache = Cache::new();
    let big = runner(&cache, "1", 130 << 20, 10 * DAY);
    let nvrtc = cache.listed(NVRTC, &["lib/libnvrtc.so.12"]);
    age(&nvrtc, 30 * DAY);
    assert!(cache.ok(&["status"])["managed_bytes"].as_u64().unwrap() > 130 << 20);
    assert!(!check(&cache, &model(&cache, "Default", 6), 6, &[]));
    assert!(!big.exists() && nvrtc.exists());
    let after = cache.ok(&["status"]);
    let managed = after["managed_bytes"].as_u64().unwrap();
    assert!(0 < managed && managed <= 128 << 20, "{after}");
}

/// What no check of this release reads goes whatever the limit: what killed writers staged,
/// what the last release kept in the layout, and another release's build directory, each as
/// large as the whole default limit
#[test]
fn what_no_check_reads_goes_at_any_limit() {
    let cache = Cache::new();
    let key = "b".repeat(64);
    let inputs = r#"{"warpspec_cache":"warpspec-inputs-v1","generated":{}}"#;
    let other_build = format!("v1/targets/{OTHER_BUILD}");
    cache.put(&format!("{other_build}/release/warpspec-host"), "x");
    cache.put("v1/target/CACHEDIR.TAG", "x");
    cache.put("v1/target/release/tla-gpu-host", "x");
    let useless = [
        cache.put(&format!("v1/code/{key}.wscode.partial-1-0"), "WS"),
        cache.put(&format!("v1/meta/{key}.wsmeta.partial-1-0"), ""),
        cache.put(&format!("v1/warm/{key}.wswarm.partial-1-0"), "WSWARM"),
        cache.put(&format!("v1/ptx/{key}.ptx.partial-1-0"), ptx()),
        cache.put(&format!("v1/cuda/{key}.cubin.partial-1-0"), cubin()),
        cache.put(&format!("v1/inputs/{key}.json"), inputs),
        cache.put(&format!("v1/inputs/{key}.json.partial-1-0"), ""),
        cache.put(
            &format!("v1/digests/{}", "b".repeat(32)),
            "warpspec-digest-v1\n1",
        ),
        cache.listed(&format!("v1/runtime/{OTHER_BUILD}"), &["host/src/lib.rs"]),
        cache.listed(&format!("v1/bundled/{OTHER_BUILD}"), &["Naturals.tla"]),
        cache.marked(&other_build),
        cache.at("v1/target"),
    ];
    let used = cache.fill_layout();
    let kept: Vec<_> = used.into_iter().map(|(_, path)| path).collect();
    assert!(!check(
        &cache,
        &model(&cache, "Any", 4),
        4,
        &["--cache-max", "1G"]
    ));
    assert_eq!(exist(&useless), [false; 12]);
    assert_eq!(exist(&kept), vec![true; kept.len()]);
}

/// A tight limit reaches every area a check writes, and only NVRTC is outside it
#[test]
fn a_tight_limit_empties_every_area_but_nvrtc() {
    let cache = Cache::new();
    let filled = cache.fill_layout();
    let foreign = cache.put("v1/code/notes", "mine");
    check(&cache, &model(&cache, "Tight", 5), 5, &["--cache-max", "1"]);
    for (area, path) in &filled {
        assert_eq!(path.exists(), *area == "nvrtc", "{path:?}");
    }
    assert!(foreign.exists());
    let after = cache.ok(&["status"]);
    assert!(after["managed_bytes"].as_u64().unwrap() <= 1, "{after}");
}

/// One entry that exceeds the limit by itself goes before older ones that fit
#[test]
fn an_entry_over_the_limit_crowds_out_none_that_fit() {
    let cache = Cache::new();
    let (a, b, c) = (
        runner(&cache, "a", 300, 3 * HOUR),
        runner(&cache, "b", 300, 2 * HOUR),
        runner(&cache, "c", 300, HOUR),
    );
    let large = runner(&cache, "d", 5000, Duration::ZERO);
    // each of the small ones and its marker come to under 400 bytes
    assert_eq!(cache.removed(&["prune", "--max-bytes", "1200"]), [large]);
    assert_eq!(cache.removed(&["prune", "--max-bytes", "800"]), [a]);
    assert!(b.exists() && c.exists());
}

/// The build directory of this release is outside the default limit, and the largest entry of
/// one the user sets
#[test]
fn a_build_directory_crowds_out_no_runner() {
    let cache = Cache::new();
    let build = format!("v1/targets/{}", build_hash());
    sparse(
        &cache,
        &format!("{build}/target/release/deps/libserde-1a2b.rlib"),
        130 << 20,
        HOUR,
    );
    let build = cache.marked(&build);
    let small = runner(&cache, "a", 300, 3 * HOUR);
    check(&cache, &model(&cache, "Outside", 3), 3, &[]);
    assert!(small.exists() && build.exists());
    check(
        &cache,
        &model(&cache, "Inside", 4),
        4,
        &["--cache-max", "128M"],
    );
    assert!(small.exists() && !build.exists());
}

#[test]
fn an_unlimited_cache_loses_nothing() {
    let cache = Cache::new();
    let huge = runner(&cache, "9", 200 << 20, 30 * DAY);
    let spec = model(&cache, "Unlimited", 5);
    check(&cache, &spec, 5, &["--cache-max", "unlimited"]);
    assert!(huge.exists());
}

/// A check that writes nothing trims nothing, whatever the cache holds by then
#[test]
fn a_warm_check_and_one_without_a_cache_evict_nothing() {
    let cache = Cache::new();
    let spec = model(&cache, "Warm", 5);
    assert!(!check(&cache, &spec, 5, &[]));
    let huge = runner(&cache, "7", 200 << 20, 20 * DAY);
    let other = cache.marked(&format!("v1/targets/{OTHER_BUILD}"));
    for args in [&[][..], &["--cache-max", "1"]] {
        assert!(check(&cache, &spec, 5, args), "{args:?}");
        assert!(huge.exists() && other.exists(), "{args:?}");
    }
    let cold = model(&cache, "Cold", 6);
    let uncached = [&["--no-cache"][..], &["--cache-max", "0"]];
    for args in uncached {
        assert!(!check(&cache, &cold, 6, args), "{args:?}");
        assert!(huge.exists() && other.exists(), "{args:?}");
    }
    assert!(!check(&cache, &cold, 6, &[]));
    assert!(!huge.exists() && !other.exists());
}

fn images(cache: &Cache) -> Vec<PathBuf> {
    let files = fs::read_dir(cache.at("v1/code")).unwrap();
    files.map(|file| file.unwrap().path()).collect()
}

/// Checks that race to write under a limit smaller than any image answer all the same, and
/// under one with room for an image and a half leave no more than that
#[test]
fn concurrent_checks_under_a_tight_limit_answer_and_keep_to_it() {
    let probe = Cache::new();
    let spec = model(&probe, "Probe", 5);
    check(&probe, &spec, 5, &[]);
    let size = fs::metadata(&images(&probe)[0]).unwrap().len();
    for limit in [1, size + size / 2] {
        let cache = Cache::new();
        let children: Vec<_> = (0..6)
            .map(|k| {
                let spec = model(&cache, &format!("Race{k}"), 5 + k);
                harness::warpspec(&["check", &spec, "--cpu", "--json", "--threads", "1"])
                    .args(JIT)
                    .arg("--cache-dir")
                    .arg(cache.root())
                    .env("WARPSPEC_CODE_CACHE_MAX", limit.to_string())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped())
                    .spawn()
                    .unwrap()
            })
            .collect();
        for (k, child) in (0u64..).zip(children) {
            let out = child.wait_with_output().unwrap();
            let report = harness::json(&out);
            assert_eq!(out.status.code(), Some(0), "{report}");
            assert_eq!(report["stats"]["distinct"], 5 + k, "{report}");
        }
        // a check whose trim found another one busy leaves it to the next that writes
        let last = model(&cache, "Last", 20);
        let (code, report) = report(
            cache
                .command(&["check", &last, "--cpu", "--json"])
                .args(JIT)
                .env("WARPSPEC_CODE_CACHE_MAX", limit.to_string()),
        );
        assert_eq!(code, Some(0), "{report}");
        let status = cache.ok(&["status"]);
        let areas = status["areas"].as_array().unwrap();
        let code = areas.iter().find(|a| a["name"] == "code");
        let left = code.map_or(0, |a| a["bytes"].as_u64().unwrap());
        assert!(left <= limit, "{left} of {limit}: {status}");
    }
}

/// The least recently used image goes first, and a check that uses one makes it recent
#[test]
fn images_go_least_recently_used_first() {
    let cache = Cache::new();
    let specs = ["A", "B", "C"].map(|name| model(&cache, name, 5));
    for spec in &specs {
        assert!(!check(&cache, spec, 5, &[]));
    }
    let code = cache.at("v1");
    age(&code, 30 * DAY);
    assert!(check(&cache, &specs[0], 5, &[]));
    let total = cache.ok(&["status"])["managed_bytes"].as_u64().unwrap();
    let room = total / 2;
    cache.ok(&["prune", "--max-bytes", &room.to_string()]);
    assert!(check(&cache, &specs[0], 5, &[]), "the used image is gone");
    let left = cache.ok(&["status"])["managed_bytes"].as_u64().unwrap();
    assert!(left <= room, "{left} of {room}");
}

/// An image larger than any a check writes, such as one a full disk cut short and a repair
/// extended, is a miss that is never read into memory
#[cfg(unix)]
#[test]
fn an_image_larger_than_any_written_is_replaced() {
    let cache = Cache::new();
    let spec = model(&cache, "Huge", 5);
    check(&cache, &spec, 5, &[]);
    let [image] = &images(&cache)[..] else {
        panic!("one image")
    };
    let size = fs::metadata(image).unwrap().len();
    let file = fs::File::options().write(true).open(image).unwrap();
    file.set_len(1 << 40).unwrap();
    drop(file);
    // the limit would remove it first, as it takes a terabyte
    assert!(!check(&cache, &spec, 5, &["--cache-max", "unlimited"]));
    assert_eq!(fs::metadata(image).unwrap().len(), size);
    assert!(check(&cache, &spec, 5, &[]));
}

#[test]
fn prune_takes_the_oldest_across_areas() {
    let cache = Cache::new();
    // none exceeds the limits below by itself, so only age decides
    let key = "e".repeat(64);
    let old = runner(&cache, "1", 600, 30 * DAY);
    let kernel = cache.put(&format!("v1/ptx/{key}.ptx"), ptx());
    age(&kernel, 20 * DAY);
    let middle = runner(&cache, "2", 500, 10 * DAY);
    let image = cache.put(&format!("v1/code/{key}.wscode"), image());
    age(&image, DAY);
    let new = runner(&cache, "3", 500, Duration::ZERO);
    let nvrtc = cache.listed(NVRTC, &["lib/libnvrtc.so.12"]);
    age(&nvrtc, 90 * DAY);

    let args = ["prune", "--max-bytes", "800", "--dry-run"];
    let planned = cache.ok(&args);
    assert_eq!(planned["dry_run"], true);
    assert_eq!(planned["max_bytes"], 800);
    assert_eq!(planned["removed_count"], 3);
    assert_eq!(planned["remaining_count"], 2);
    let freed = planned["freed_bytes"].as_u64().unwrap();
    let left = planned["remaining_bytes"].as_u64().unwrap();
    assert!(left <= 800);
    let status = cache.ok(&["status"]);
    assert_eq!(
        status["managed_bytes"],
        freed + left,
        "a dry run removed something"
    );
    let first: &Path = planned["removed"][0]["path"].as_str().unwrap().as_ref();
    assert_eq!(first, old, "{planned}");
    let mut expected = vec![old, kernel, middle.clone()];
    expected.sort();
    assert_eq!(paths(&planned["removed"]), expected);

    let by_age = cache.ok(&["prune", "--max-age", "15", "--dry-run"]);
    assert_eq!(by_age["max_age_days"], 15);
    expected.retain(|path| *path != middle);
    assert_eq!(paths(&by_age["removed"]), expected);
    assert_eq!(cache.removed(&["prune", "--max-age", "15"]), expected);
    assert_eq!(cache.removed(&["prune", "--max-bytes", "800"]), [middle]);
    assert!(new.exists() && image.exists() && nvrtc.exists());
    assert_eq!(
        cache.ok(&["prune", "--max-bytes", "1M"])["removed_count"],
        0
    );
}

/// Without a limit of its own `prune` takes the configured one
#[test]
fn prune_takes_its_limit_from_the_environment() {
    let cache = Cache::new();
    let model = runner(&cache, "1", 2000, DAY);
    let prune = |limit: &str| {
        let mut command = cache.command(&["cache", "prune", "--json"]);
        report(command.env("WARPSPEC_CACHE_MAX", limit))
    };
    let (code, refused) = prune("unlimited");
    assert_eq!(code, Some(1), "{refused}");
    let why = refused["error"].as_str().unwrap();
    assert!(why.contains("WARPSPEC_CACHE_MAX"), "{why}");
    assert_eq!(prune("5Q").0, Some(1));
    assert!(model.exists());
    let (code, pruned) = prune("100");
    assert_eq!(code, Some(0), "{pruned}");
    assert_eq!(pruned["max_bytes"], 100);
    assert_eq!(paths(&pruned["removed"]), [model]);
}

/// An age too long for a duration is refused rather than wrapped to a short one
#[test]
fn prune_refuses_ages_and_sizes_it_cannot_read() {
    let cache = Cache::new();
    let model = runner(&cache, "1", 2000, 90 * DAY);
    for args in [
        ["--max-age", "213503982334602"],
        ["--max-age", "18446744073709551616"],
        ["--max-age", "-3"],
        ["--max-age", "1.5"],
        ["--max-age", "soon"],
        ["--max-bytes", "5Q"],
        ["--max-bytes", "-1"],
        ["--max-bytes", "99999999999T"],
    ] {
        let out = cache
            .command(&["cache", "prune", "--json"])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1), "{args:?}: {out:?}");
        let said = String::from_utf8_lossy(&out.stderr) + String::from_utf8_lossy(&out.stdout);
        assert!(said.contains(args[0]), "{args:?}: {said}");
    }
    let both = ["prune", "--max-age", "1", "--max-bytes", "1"];
    let out = cache.command(&["cache"]).args(both).output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    assert!(model.exists());
}

/// What killed writers staged goes from `prune` at any limit, and entries that fit it stay
#[test]
fn prune_below_its_limit_still_removes_staged_files() {
    for limit in [["--max-bytes", "10G"], ["--max-age", "3650"]] {
        let cache = Cache::new();
        let key = "b".repeat(64);
        let kept: Vec<_> = cache.fill_layout().into_iter().map(|(_, p)| p).collect();
        let mut staged = vec![
            cache.put(&format!("v1/code/{key}.wscode.partial-1-0"), "WS"),
            cache.put(&format!("v1/meta/{key}.wsmeta.partial-1-0"), ""),
            cache.put(&format!("v1/ptx/{key}.ptx.partial-1-0"), ptx()),
        ];
        staged.sort();
        let foreign = cache.put(&format!("v1/ptx/{key}.cubin.partial-1-0"), "my notes");
        assert_eq!(cache.removed(&[&["prune"][..], &limit].concat()), staged);
        assert!(foreign.exists());
        assert_eq!(exist(&kept), vec![true; kept.len()]);
    }
}
