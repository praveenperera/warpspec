//! Bounded auto-eviction across all managed areas of the cache's layout (`v1/`): default 128 MiB
//! cap, `WARPSPEC_CACHE_MAX` and `--cache-max`, stale-version-first then LRU trimming at the end
//! of a session that wrote, only while no other process holds the layout's `cache.lock`,
//! warm-hit non-eviction, `--no-cache`, protection of `nvrtc/`, lock files, the session's own
//! entries, symlinks, mixed `target/` trees and everything releases before the layout wrote
//! outside it, concurrent writers, and `warpspec cache status` / `prune` / `clean`

#[path = "support/harness.rs"]
mod harness;

use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, SystemTime};

use harness::{counts, json, plant_cache_file, stamp_nvrtc, stdout};
use serde_json::Value;

const HOUR: Duration = Duration::from_secs(3600);
const DAY: Duration = Duration::from_secs(86_400);

/// The lock-coordinated layout under the cache directory `cache`, where checks keep everything
/// but `nvrtc/`
fn layout(cache: &Path) -> PathBuf {
    cache.join("v1")
}

/// A simple modulo counter spec reaching `n` distinct states
fn spec(dir: &Path, name: &str, n: u32) -> PathBuf {
    let tla = dir.join(format!("{name}.tla"));
    std::fs::write(
        &tla,
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % {n}\nInRange == x < {n}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(
        dir.join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\nINVARIANT InRange\n",
    )
    .unwrap();
    tla
}

fn bare(args: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.args(args)
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_ISOLATE_RUNNER")
        .env_remove("WARPSPEC_CPU_BACKEND");
    cmd
}

fn check_cmd(tla: &Path, cache: &Path) -> Command {
    let mut cmd = bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--cache-dir",
    ]);
    cmd.arg(cache).arg(tla);
    cmd
}

fn run_ok(cmd: &mut Command) -> Output {
    let o = cmd.output().expect("run warpspec");
    assert!(
        o.status.success(),
        "exit {:?}\nstdout: {}\nstderr: {}",
        o.status.code(),
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    o
}

fn status_json(cache: &Path, env_max: Option<&str>) -> Value {
    let mut cmd = bare(&["cache", "status", "--json", "--cache-dir"]);
    cmd.arg(cache);
    if let Some(v) = env_max {
        cmd.env("WARPSPEC_CACHE_MAX", v);
    }
    json(&run_ok(&mut cmd))
}

/// Writes a regular file of `bytes` bytes at `root/rel` with mtime `ago` before now, in the
/// format and stamped directory a check leaves in the layout ([`plant_cache_file`])
fn write_aged(root: &Path, rel: &str, bytes: usize, ago: Duration) -> PathBuf {
    let path = root.join(rel);
    plant_cache_file(&path, bytes);
    set_age(&path, ago);
    path
}

/// Writes a sparse file of `bytes` apparent bytes at `root/rel` with mtime `ago` before now, in
/// a stamped directory where a check leaves one ([`plant_cache_file`])
fn write_sparse_aged(root: &Path, rel: &str, bytes: u64, ago: Duration) -> PathBuf {
    let path = root.join(rel);
    plant_cache_file(&path, 0);
    let f = File::options().write(true).open(&path).unwrap();
    f.set_len(bytes).unwrap();
    drop(f);
    set_age(&path, ago);
    path
}

fn set_age(path: &Path, ago: Duration) {
    File::options()
        .write(true)
        .open(path)
        .unwrap()
        .set_modified(SystemTime::now() - ago)
        .unwrap();
}

/// Plants a valid warpspec `v1/targets/<hash>/` cargo build directory with its ownership marker
/// and mtime `ago`
fn plant_host_target(cache: &Path, hash: &str, bin_bytes: u64, ago: Duration) -> PathBuf {
    let marker = cache.join(format!("targets/{hash}/.warpspec-target"));
    std::fs::create_dir_all(marker.parent().unwrap()).unwrap();
    std::fs::write(&marker, format!("warpspec-host-target\n{hash}\n")).unwrap();
    set_age(&marker, ago);
    plant_legacy_host_target(cache, hash, bin_bytes, ago)
}

/// Plants a legacy (pre-`v1/`, markerless) `targets/<hash>/` cargo build directory with mtime `ago`
fn plant_legacy_host_target(cache: &Path, hash: &str, bin_bytes: u64, ago: Duration) -> PathBuf {
    write_aged(
        cache,
        &format!("targets/{hash}/CACHEDIR.TAG"),
        TAG.len(),
        ago,
    );
    write_sparse_aged(
        cache,
        &format!("targets/{hash}/release/tla-gpu-host"),
        bin_bytes,
        ago,
    )
}

/// Plants a valid warpspec `v1/target-oxide/<arch>/` cargo build directory with its ownership
/// marker and mtime `ago`
fn plant_oxide_target(cache: &Path, arch: &str, lib_bytes: usize, ago: Duration) -> PathBuf {
    let marker = cache.join(format!("target-oxide/{arch}/.warpspec-target"));
    std::fs::create_dir_all(marker.parent().unwrap()).unwrap();
    std::fs::write(&marker, format!("warpspec-oxide-target\n{arch}\n")).unwrap();
    set_age(&marker, ago);
    write_aged(
        cache,
        &format!("target-oxide/{arch}/CACHEDIR.TAG"),
        TAG.len(),
        ago,
    );
    write_aged(
        cache,
        &format!("target-oxide/{arch}/release/libtla_gpu_kernels.rlib"),
        lib_bytes,
        ago,
    )
}

/// Lowercase hex SHA-256 of `bytes`
fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// Writes `.complete` for a planted `runtime/` or `bundled/` tree: a `warpspec-tree-v1`
/// manifest inside `v1/`, or plain `hash` for legacy pre-`v1/` fixtures
fn write_tree_complete(
    cache: &Path,
    kind: &str,
    hash: &str,
    file_rel: &str,
    file_path: &Path,
    ago: Duration,
) {
    let marker = cache.join(format!("{kind}/{hash}/.complete"));
    let text = if cache.file_name().is_some_and(|n| n == "v1") {
        let bytes = std::fs::read(file_path).unwrap();
        format!(
            "warpspec-tree-v1\n{kind} {hash}\n{} {} {file_rel}\n",
            sha256_hex(&bytes),
            bytes.len()
        )
    } else {
        hash.to_string()
    };
    std::fs::write(&marker, text).unwrap();
    set_age(&marker, ago);
}

/// Plants a valid warpspec `runtime/<hash>/` source tree with mtime `ago`
fn plant_runtime(cache: &Path, hash: &str, manifest_bytes: usize, ago: Duration) -> PathBuf {
    let manifest = write_aged(
        cache,
        &format!("runtime/{hash}/host/Cargo.toml"),
        manifest_bytes,
        ago,
    );
    write_tree_complete(cache, "runtime", hash, "host/Cargo.toml", &manifest, ago);
    manifest
}

/// Plants a valid warpspec `bundled/<hash>/` module tree with mtime `ago`
fn plant_bundled(cache: &Path, hash: &str, bags_bytes: usize, ago: Duration) -> PathBuf {
    let bags = write_aged(
        cache,
        &format!("bundled/{hash}/gen/modules/Bags.tla"),
        bags_bytes,
        ago,
    );
    write_tree_complete(cache, "bundled", hash, "gen/modules/Bags.tla", &bags, ago);
    bags
}

#[test]
fn default_128_mib_cap_evicts_excess_managed_entries_and_protects_nvrtc() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let big_model = write_sparse_aged(
        &v1,
        "models/11111111111111111111/model.rs",
        130 << 20,
        10 * DAY,
    );
    let nvrtc = write_sparse_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        200 << 20,
        30 * DAY,
    );
    // the library and the manifest its install wrote
    let nvrtc_bytes = (200u64 << 20) + stamp_nvrtc(&cache.join("nvrtc/12.9.86-linux-x86_64"));

    let before = status_json(&cache, None);
    assert_eq!(before["max_bytes"], 128u64 << 20, "{before}");
    assert_eq!(before["cap"]["mode"], "bounded", "{before}");
    // the model and its 36-byte stamp
    assert_eq!(before["managed_bytes"], (130u64 << 20) + 36, "{before}");
    assert_eq!(before["nvrtc_bytes"], nvrtc_bytes, "{before}");
    assert_eq!(before["non_evicted_bytes"], nvrtc_bytes, "{before}");

    let tla = spec(t.path(), "DefaultCap", 6);
    let out = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&out).0, 6);

    assert!(
        !big_model.exists(),
        "130 MiB old model should be evicted under 128 MiB default cap"
    );
    assert!(nvrtc.exists(), "nvrtc/ must never be evicted");

    let after = status_json(&cache, None);
    assert!(
        after["managed_bytes"].as_u64().unwrap() <= 128 << 20,
        "managed bytes exceeded 128 MiB default cap: {after}"
    );
    assert_eq!(after["nvrtc_bytes"], nvrtc_bytes, "{after}");
}

#[test]
fn write_time_eviction_covers_all_managed_areas_and_stale_versions_first() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);

    // stale versions and dead partials across managed areas
    let stale_runtime = plant_runtime(&v1, "0000000000000000", 4096, DAY);
    let stale_bundled = plant_bundled(&v1, "0000000000000000", 4096, DAY);
    let stale_target = plant_host_target(&v1, "0000000000000000", 8192, DAY);
    let legacy_tag = write_aged(&v1, "target/CACHEDIR.TAG", 64, DAY);
    let legacy_bin = write_aged(&v1, "target/release/tla-gpu-host", 8192, DAY);
    let stale_code = write_aged(
        &v1,
        &format!("code/0000000000000000-{}.wscode", "a".repeat(40)),
        4096,
        DAY,
    );
    let dead_input_partial = write_aged(
        &v1,
        &format!("inputs/{}.json.partial-99", "b".repeat(64)),
        1024,
        2 * HOUR,
    );
    let dead_ptx_tmp = write_aged(&v1, "ptx/22222222222222222222.ptx.99.tmp", 1024, 2 * HOUR);

    // brand-new partial files, whose writers are just as dead
    let new_input_partial = write_aged(
        &v1,
        &format!("inputs/{}.json.partial-88", "c".repeat(64)),
        512,
        Duration::ZERO,
    );
    let new_ptx_tmp = write_aged(
        &v1,
        "ptx/33333333333333333333.ptx.88.tmp",
        512,
        Duration::ZERO,
    );

    // old LRU entries across every managed area
    let old_model = write_aged(
        &v1,
        "models/aaaaaaaaaaaaaaaaaaaa/model.rs",
        16_384,
        30 * DAY,
    );
    let _old_zero = write_aged(
        &v1,
        "models/aaaaaaaaaaaaaaaaaaaa/zero/1234567890abcdef1234/model.json",
        4096,
        30 * DAY,
    );
    let old_metal_dir = write_aged(
        &v1,
        "models/bbbbbbbbbbbbbbbbbbbb/0123456789abcdef-0123456789abcdef01234567.metalarchive",
        16_384,
        25 * DAY,
    );
    let old_input = write_aged(
        &v1,
        &format!("inputs/{}.json", "d".repeat(64)),
        8192,
        24 * DAY,
    );
    let old_ptx = write_aged(&v1, "ptx/44444444444444444444.ptx", 8192, 23 * DAY);
    let old_cuda = write_aged(&v1, "cuda/55555555555555555555.cubin", 8192, 22 * DAY);
    let old_digest = write_aged(&v1, &format!("digests/{}", "e".repeat(32)), 8192, 21 * DAY);
    let old_oxide = plant_oxide_target(&v1, "sm_120", 16_384, 20 * DAY);

    // non-evicted entries must survive
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        32_768,
        40 * DAY,
    );
    stamp_nvrtc(&cache.join("nvrtc/12.9.86-linux-x86_64"));
    let tmp_dir = write_aged(&v1, "tmp/gen-123-456-0/model.rs", 256, 5 * DAY);
    let spill_dir = write_aged(&v1, "spill/warpspec-spill-123-456/chunk", 256, 5 * DAY);
    let foreign = write_aged(&v1, "notes.txt", 32, 60 * DAY);

    let tla = spec(t.path(), "AllAreas", 5);
    let out = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "1K"),
    ));
    assert_eq!(counts(&out).0, 5);
    assert_eq!(out["cache"]["hit"], false);

    // all stale version dirs and dead partials are gone (including legacy target/)
    for gone in [
        &stale_runtime,
        &stale_bundled,
        &stale_target,
        &legacy_tag,
        &legacy_bin,
        &stale_code,
        &dead_input_partial,
        &dead_ptx_tmp,
        // the trim holds the layout exclusively, so no writer of a partial file is alive
        &new_input_partial,
        &new_ptx_tmp,
    ] {
        assert!(!gone.exists(), "stale entry survived: {}", gone.display());
    }
    assert!(
        !v1.join("target").exists(),
        "empty legacy target/ directory survived"
    );

    // all old LRU entries across every managed area are evicted
    for gone in [
        &old_model,
        &old_metal_dir,
        &old_input,
        &old_ptx,
        &old_cuda,
        &old_digest,
        &old_oxide,
    ] {
        assert!(!gone.exists(), "old LRU entry survived: {}", gone.display());
    }

    // non-evicted areas and active bundled survive
    for kept in [&nvrtc, &tmp_dir, &spill_dir, &foreign] {
        assert!(
            kept.exists(),
            "protected entry was evicted: {}",
            kept.display()
        );
    }

    // just-written model and code survive and serve the next warm check
    let warm = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "1K"),
    ));
    assert_eq!(counts(&warm).0, 5);
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
}

#[test]
fn just_written_entry_survives_when_larger_than_cap_and_zero_cap() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let old = write_aged(&v1, "models/12121212121212121212/model.rs", 4096, 10 * DAY);

    let first_spec = spec(t.path(), "TinyCap", 4);
    let first = json(&run_ok(
        check_cmd(&first_spec, &cache).args(["--cache-max", "1"]),
    ));
    assert_eq!(counts(&first).0, 4);
    assert!(
        !old.exists(),
        "old model should be evicted under --cache-max 1"
    );

    // the just-written entry exceeds 1 byte yet survived, so a repeat check hits it
    let warm = json(&run_ok(
        check_cmd(&first_spec, &cache).args(["--cache-max", "1"]),
    ));
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
    let first_dir = PathBuf::from(first["cache"]["dir"].as_str().unwrap());
    assert!(first_dir.is_dir());

    // WARPSPEC_CACHE_MAX=0 evicts the previous spec's model while keeping the newly written one
    let second_spec = spec(t.path(), "ZeroCap", 7);
    let second = json(&run_ok(
        check_cmd(&second_spec, &cache).env("WARPSPEC_CACHE_MAX", "0"),
    ));
    assert_eq!(counts(&second).0, 7);
    assert!(
        !first_dir.exists(),
        "previous model should be evicted under WARPSPEC_CACHE_MAX=0"
    );
    let second_dir = PathBuf::from(second["cache"]["dir"].as_str().unwrap());
    assert!(
        second_dir.is_dir(),
        "just-written model must survive under WARPSPEC_CACHE_MAX=0"
    );
}

#[test]
fn unlimited_disables_eviction_and_invalid_cap_fails_explicitly() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let huge = write_sparse_aged(
        &v1,
        "models/99999999999999999999/model.rs",
        200 << 20,
        30 * DAY,
    );
    let tla = spec(t.path(), "Unlimited", 5);

    let out = json(&run_ok(
        check_cmd(&tla, &cache).env("WARPSPEC_CACHE_MAX", "unlimited"),
    ));
    assert_eq!(counts(&out).0, 5);
    assert!(
        huge.exists(),
        "unlimited cap must not evict existing entries"
    );

    let st = status_json(&cache, Some("unlimited"));
    assert_eq!(st["cap"]["mode"], "unlimited", "{st}");
    assert_eq!(st["max_bytes"], Value::Null, "{st}");

    // invalid WARPSPEC_CACHE_MAX fails check with exit 1 and reports invalid in status
    let bad = check_cmd(&tla, &cache)
        .env("WARPSPEC_CACHE_MAX", "5Q")
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(1), "stdout: {}", stdout(&bad));
    assert!(
        stdout(&bad).contains("WARPSPEC_CACHE_MAX"),
        "expected WARPSPEC_CACHE_MAX in error: {}",
        stdout(&bad)
    );

    let bad_flag = check_cmd(&tla, &cache)
        .args(["--cache-max", "not-a-size"])
        .output()
        .unwrap();
    assert_eq!(bad_flag.status.code(), Some(1));

    let bad_status = status_json(&cache, Some("5Q"));
    assert_eq!(bad_status["cap"]["mode"], "invalid", "{bad_status}");
    assert!(
        bad_status["cap"]["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_CACHE_MAX"),
        "{bad_status}"
    );
}

#[test]
fn warm_hit_never_evicts_even_when_cache_exceeds_cap() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let spec_a = spec(t.path(), "WarmA", 5);

    let cold = json(&run_ok(&mut check_cmd(&spec_a, &cache)));
    assert_eq!(cold["cache"]["hit"], false);
    assert_eq!(counts(&cold).0, 5);

    // plant oversized + stale entries AFTER warming spec A
    let huge_model = write_sparse_aged(
        &v1,
        "models/77777777777777777777/model.rs",
        200 << 20,
        20 * DAY,
    );
    let stale_target = plant_host_target(&v1, "0000000000000000", 8192, DAY);
    let stale_ptx = write_aged(&v1, "ptx/88888888888888888888.ptx", 4096, DAY);
    let stale_code = write_aged(
        &v1,
        &format!("code/0000000000000000-{}.wscode", "f".repeat(40)),
        4096,
        DAY,
    );

    // warm hit under default 128 MiB cap AND under --cache-max 1 must NOT scan or evict
    for extra in [&[][..], &["--cache-max", "1"][..]] {
        let warm = json(&run_ok(check_cmd(&spec_a, &cache).args(extra)));
        assert_eq!(warm["cache"]["hit"], true, "{warm}");
        assert_eq!(warm["cache"]["inputs_hit"], true, "{warm}");
        assert_eq!(counts(&warm).0, 5);
        assert!(huge_model.exists(), "warm hit evicted models/");
        assert!(stale_target.exists(), "warm hit evicted targets/");
        assert!(stale_ptx.exists(), "warm hit evicted ptx/");
        assert!(stale_code.exists(), "warm hit evicted code/");
    }

    // a cold check of a different spec writes and DOES trigger eviction
    let spec_b = spec(t.path(), "ColdB", 6);
    let cold_b = json(&run_ok(&mut check_cmd(&spec_b, &cache)));
    assert_eq!(counts(&cold_b).0, 6);
    assert!(!huge_model.exists(), "write should evict 200 MiB model");
    assert!(!stale_target.exists(), "write should evict stale target");
    assert!(!stale_code.exists(), "write should evict stale code");
}

/// A check holds only the layout's `cache.lock` shared while it reads a model, a runtime tree or
/// anything else, with no lock of its own on the entry. No other check may remove anything
/// while any such holder exists, so the trim at the end of a session that wrote runs only when
/// it gets `cache.lock` exclusively
#[test]
fn a_cache_lock_holder_defers_the_trim() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);

    let stale_target = plant_host_target(&v1, "0000000000000000", 8192, DAY);
    let oxide_target = plant_oxide_target(&v1, "sm_120", 8192, DAY);
    let stale_runtime = plant_runtime(&v1, "0000000000000000", 4096, DAY);
    let stale_bundled = plant_bundled(&v1, "0000000000000000", 4096, DAY);
    let read_model = write_aged(&v1, "models/aaaaaaaaaaaaaaaaaaaa/model.rs", 8192, 10 * DAY);
    let locks = [
        write_aged(&cache, "nvrtc/install.lock", 0, 10 * DAY),
        write_aged(&v1, "build.lock", 0, 10 * DAY),
        write_aged(&v1, "runtime-0000000000000000.lock", 0, 10 * DAY),
    ];

    // another check reading `read_model`: `cache.lock` shared, nothing else
    let legacy = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(v1.join("cache.lock"))
        .unwrap();
    legacy.lock_shared().unwrap();

    let first = spec(t.path(), "BesideLegacy", 4);
    let out = json(&run_ok(
        check_cmd(&first, &cache).args(["--cache-max", "0"]),
    ));
    assert_eq!(counts(&out).0, 4);
    for kept in [
        &stale_target,
        &oxide_target,
        &stale_runtime,
        &stale_bundled,
        &read_model,
    ] {
        assert!(
            kept.exists(),
            "evicted beside a cache.lock holder: {}",
            kept.display()
        );
    }
    assert_eq!(
        std::fs::read(&read_model).unwrap().len(),
        8192,
        "the model an older check reads was rewritten"
    );

    // once no other process holds the cache, the next session that writes trims it
    drop(legacy);
    let second = spec(t.path(), "AfterLegacy", 5);
    let out = json(&run_ok(
        check_cmd(&second, &cache).args(["--cache-max", "0"]),
    ));
    assert_eq!(counts(&out).0, 5);
    for gone in [
        &stale_target,
        &oxide_target,
        &stale_runtime,
        &stale_bundled,
        &read_model,
    ] {
        assert!(!gone.exists(), "survived a free trim: {}", gone.display());
    }
    assert!(
        PathBuf::from(out["cache"]["dir"].as_str().unwrap()).is_dir(),
        "the trim removed the model its own session used"
    );
    for lock in locks.iter().chain([&v1.join("cache.lock")]) {
        assert!(lock.exists(), "lock file was removed: {}", lock.display());
    }
}

#[cfg(unix)]
#[test]
fn symlinks_are_never_followed_or_deleted_by_eviction_or_prune() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let outside = t.path().join("outside");
    std::fs::create_dir_all(&outside).unwrap();
    let secret = outside.join("secret.txt");
    std::fs::write(&secret, "do not touch").unwrap();

    let links = [
        v1.join("models/11111111111111111111"),
        v1.join(format!("inputs/{}.json", "1".repeat(64))),
        v1.join(format!("code/0000000000000000-{}.wscode", "1".repeat(40))),
        v1.join("ptx/11111111111111111111.ptx"),
        v1.join("cuda/11111111111111111111.cubin"),
        cache.join(format!("digests/{}", "1".repeat(32))),
        v1.join("targets/0000000000000000"),
    ];
    for (idx, link) in links.iter().enumerate() {
        std::fs::create_dir_all(link.parent().unwrap()).unwrap();
        let target = if idx == 0 || idx == links.len() - 1 {
            &outside
        } else {
            &secret
        };
        symlink(target, link).unwrap();
    }

    let tla = spec(t.path(), "SymCheck", 4);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 4);

    let prune_out = json(&run_ok(
        bare(&[
            "cache",
            "prune",
            "--max-bytes",
            "0",
            "--json",
            "--cache-dir",
        ])
        .arg(&cache),
    ));
    assert_eq!(prune_out["refused"], Value::Null);

    assert_eq!(std::fs::read_to_string(&secret).unwrap(), "do not touch");
    for link in &links {
        assert!(
            std::fs::symlink_metadata(link).is_ok(),
            "symlink was removed: {}",
            link.display()
        );
    }

    let st = status_json(&cache, None);
    let other = st["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .expect("symlinks reported under other");
    assert_eq!(other["managed"], false);
    assert_eq!(other["entries"], links.len() as u64, "{other}");
}

#[test]
fn concurrent_checks_under_tight_cap_all_succeed() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let specs: Vec<(PathBuf, u64)> = (0..6)
        .map(|k| (spec(t.path(), &format!("Conc{k}"), 5 + k), u64::from(5 + k)))
        .collect();
    let children: Vec<_> = specs
        .iter()
        .map(|(tla, _)| {
            check_cmd(tla, &cache)
                .args(["--cache-max", "1"])
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("spawn warpspec check")
        })
        .collect();
    for (child, (_, expected)) in children.into_iter().zip(specs.iter()) {
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "concurrent check failed: {}\n{}",
            stdout(&out),
            String::from_utf8_lossy(&out.stderr)
        );
        let v = json(&out);
        assert_eq!(counts(&v).0, *expected, "{v}");
    }
}

#[test]
fn cache_prune_uses_configured_cap_and_covers_all_managed_areas() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    // warm one spec so the active bundled/<hash>/ exists
    let tla = spec(t.path(), "PruneAll", 5);
    run_ok(&mut check_cmd(&tla, &cache));

    let active_bundled: Vec<PathBuf> = std::fs::read_dir(v1.join("bundled"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(active_bundled.len(), 1, "{active_bundled:?}");

    let stale_bundled = plant_bundled(&v1, "0000000000000000", 4096, DAY);
    let stale_runtime = plant_runtime(&v1, "0000000000000000", 4096, DAY);
    let stale_target = plant_host_target(&v1, "0000000000000000", 8192, DAY);
    let oxide = plant_oxide_target(&v1, "sm_120", 4096, 5 * DAY);
    let ptx = write_aged(&v1, "ptx/11111111111111111111.ptx", 4096, 5 * DAY);
    let cuda = write_aged(&v1, "cuda/22222222222222222222.cubin", 4096, 5 * DAY);
    let digest = write_aged(&v1, &format!("digests/{}", "a".repeat(32)), 4096, 5 * DAY);
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        8192,
        30 * DAY,
    );
    stamp_nvrtc(&cache.join("nvrtc/12.9.86-linux-x86_64"));

    // bare `warpspec cache prune` with WARPSPEC_CACHE_MAX=100 prunes all managed areas down to 100 B
    let mut cmd = bare(&["cache", "prune", "--json", "--cache-dir"]);
    cmd.arg(&cache).env("WARPSPEC_CACHE_MAX", "100");
    let v = json(&run_ok(&mut cmd));
    assert_eq!(v["max_bytes"], 100, "{v}");
    assert!(v["removed_count"].as_u64().unwrap() >= 7, "{v}");

    for gone in [
        &stale_bundled,
        &stale_runtime,
        &stale_target,
        &oxide,
        &ptx,
        &cuda,
        &digest,
    ] {
        assert!(
            !gone.exists(),
            "prune left managed entry: {}",
            gone.display()
        );
    }
    assert!(
        active_bundled[0].exists(),
        "prune must preserve active bundled/<hash>/"
    );
    assert!(nvrtc.exists(), "prune must never remove nvrtc/");

    // bare `warpspec cache prune` with WARPSPEC_CACHE_MAX=unlimited refuses cleanly
    let o = bare(&["cache", "prune", "--json", "--cache-dir"])
        .arg(&cache)
        .env("WARPSPEC_CACHE_MAX", "unlimited")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(
        json(&o)["error"]
            .as_str()
            .unwrap()
            .contains("WARPSPEC_CACHE_MAX"),
        "{}",
        stdout(&o)
    );
}

/// Recursively copies `src` directory to `dst`
fn copy_dir_all(src: &Path, dst: &Path) {
    std::fs::create_dir_all(dst).unwrap();
    for entry in std::fs::read_dir(src).unwrap() {
        let entry = entry.unwrap();
        let target = dst.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_dir_all(&entry.path(), &target);
        } else {
            std::fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// Recursively sums file sizes under `path`
fn dir_bytes(path: &Path) -> u64 {
    let mut total = 0u64;
    for entry in std::fs::read_dir(path).unwrap() {
        let entry = entry.unwrap();
        let meta = entry.metadata().unwrap();
        if meta.is_dir() {
            total += dir_bytes(&entry.path());
        } else {
            total += meta.len();
        }
    }
    total
}

/// `cache prune` holds the same managed bytes to the cap as `cache status` and write-time
/// eviction: an active `bundled/<hash>/` tree it never removes still counts, so a removable
/// model that puts the total over the cap goes, and the bytes left match `cache status`
#[test]
fn prune_counts_retained_active_runtime_toward_the_cap() {
    let t = tempfile::tempdir().unwrap();
    // a warm check populates the running binary's genuine embedded bundled/<hash>/ tree
    let warm = t.path().join("warm");
    let tla = spec(t.path(), "PruneHash", 3);
    run_ok(check_cmd(&tla, &warm).args(["--cache-max", "unlimited"]));
    let hashes: Vec<String> = std::fs::read_dir(layout(&warm).join("bundled"))
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(hashes.len(), 1, "{hashes:?}");

    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let retained = v1.join("bundled").join(&hashes[0]);
    copy_dir_all(&layout(&warm).join("bundled").join(&hashes[0]), &retained);
    let retained_bytes = dir_bytes(&retained);
    assert!(retained_bytes > 0);
    let model = write_aged(
        &v1,
        &format!("models/{}/model.rs", "1".repeat(20)),
        50,
        HOUR,
    );
    let cap_str = retained_bytes.to_string();
    assert_eq!(
        status_json(&cache, Some(&cap_str))["managed_bytes"],
        retained_bytes + 86
    );

    let mut cmd = bare(&["cache", "prune", "--json", "--cache-dir"]);
    cmd.arg(&cache).env("WARPSPEC_CACHE_MAX", &cap_str);
    let v = json(&run_ok(&mut cmd));
    assert_eq!(v["max_bytes"], retained_bytes, "{v}");
    assert_eq!(v["removed_count"], 1, "{v}");
    assert_eq!(v["freed_bytes"], 86, "{v}");
    assert_eq!(v["remaining_count"], 1, "{v}");
    assert_eq!(v["remaining_bytes"], retained_bytes, "{v}");
    assert!(!model.exists(), "prune kept a removable model over the cap");
    assert!(retained.exists(), "prune removed the active bundled tree");

    let after = status_json(&cache, Some(&cap_str));
    assert_eq!(after["managed_bytes"], v["remaining_bytes"], "{after}");
}

/// An unrelated Cargo `target/` directory (standard `CACHEDIR.TAG` without warpspec's
/// `tla-gpu-host`, or any `target/` beside a `Cargo.toml`) is treated as foreign and never
/// deleted by checks, `cache prune`, or `cache clean --target`. A genuine legacy warpspec
/// `target/` is accounted and pruned as one atomic unit so its tag can never be dropped alone
#[test]
fn foreign_cargo_target_is_never_deleted_and_legacy_target_is_atomic() {
    let t = tempfile::tempdir().unwrap();
    let tag_text = "Signature: 8a477f597d28d172789f06886806bc55\n";

    // case 1: ordinary Cargo target/ without tla-gpu-host
    let project = t.path().join("project");
    std::fs::create_dir_all(project.join("target/release")).unwrap();
    std::fs::write(project.join("target/CACHEDIR.TAG"), tag_text).unwrap();
    let artifact = project.join("target/release/independent-artifact");
    std::fs::write(&artifact, "ordinary Cargo project output\n").unwrap();
    let tla = spec(t.path(), "ForeignTarget", 3);
    let out = json(&run_ok(&mut check_cmd(&tla, &project)));
    assert_eq!(counts(&out).0, 3);
    assert!(artifact.exists(), "ordinary Cargo target/ was deleted");
    let st = status_json(&project, None);
    let other_bytes = st["non_evicted_bytes"].as_u64().unwrap();
    assert!(other_bytes >= tag_text.len() as u64 + 30, "{st}");
    run_ok(
        bare(&[
            "cache",
            "prune",
            "--max-bytes",
            "0",
            "--json",
            "--cache-dir",
        ])
        .arg(&project),
    );
    assert!(artifact.exists(), "prune deleted ordinary Cargo target/");
    run_ok(bare(&["cache", "clean", "--target", "--json", "--cache-dir"]).arg(&project));
    assert!(
        artifact.exists(),
        "clean --target deleted ordinary Cargo target/"
    );

    // case 2: Cargo workspace root (Cargo.toml present) even if target/ holds tla-gpu-host
    let repo = t.path().join("repo");
    std::fs::create_dir_all(repo.join("target/release")).unwrap();
    std::fs::write(repo.join("Cargo.toml"), "[package]\nname = \"demo\"\n").unwrap();
    std::fs::write(repo.join("target/CACHEDIR.TAG"), tag_text).unwrap();
    let repo_host = repo.join("target/release/tla-gpu-host");
    std::fs::write(&repo_host, "workspace build output\n").unwrap();
    let out = json(&run_ok(&mut check_cmd(&tla, &repo)));
    assert_eq!(counts(&out).0, 3);
    assert!(repo_host.exists(), "Cargo workspace target/ was deleted");

    // case 3: genuine legacy warpspec target/ is pruned atomically (tag never dropped alone)
    let legacy = t.path().join("legacy");
    let tag = write_aged(
        &layout(&legacy),
        "target/CACHEDIR.TAG",
        tag_text.len(),
        30 * DAY,
    );
    std::fs::write(&tag, tag_text).unwrap();
    set_age(&tag, 30 * DAY);
    let host_bin = write_aged(&layout(&legacy), "target/release/tla-gpu-host", 80, DAY);
    let before = status_json(&legacy, None);
    assert_eq!(before["managed_bytes"], 80 + tag_text.len() as u64);
    assert_eq!(before["non_evicted_bytes"], 0);
    let pruned = json(&run_ok(
        bare(&[
            "cache",
            "prune",
            "--max-bytes",
            "80",
            "--json",
            "--cache-dir",
        ])
        .arg(&legacy),
    ));
    assert_eq!(pruned["removed_count"], 1, "{pruned}");
    assert_eq!(pruned["remaining_bytes"], 0, "{pruned}");
    assert!(!tag.exists() && !host_bin.exists() && !layout(&legacy).join("target").exists());
    let after = status_json(&legacy, None);
    assert_eq!(after["managed_bytes"], 0, "{after}");
    assert_eq!(after["non_evicted_bytes"], 0, "{after}");
}

/// A symlink at `cache/models` is never followed by `sweep_orphans`, `cache clean --code`,
/// `cache prune`, or `warpspec gen`, leaving external lock-shaped files untouched
#[cfg(unix)]
#[test]
fn symlinked_models_dir_never_deletes_external_lock_files() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let tla = spec(t.path(), "SymSweep", 3);
    for (idx, mode) in ["clean_code", "prune", "gen"].into_iter().enumerate() {
        let root = t.path().join(format!("cache-{idx}"));
        std::fs::create_dir_all(layout(&root)).unwrap();
        let outside = t.path().join(format!("outside-{idx}"));
        std::fs::create_dir_all(&outside).unwrap();
        let witness = outside.join(format!("{}.lock", "a".repeat(20)));
        std::fs::write(&witness, "outside lock\n").unwrap();
        symlink(&outside, layout(&root).join("models")).unwrap();

        match mode {
            "clean_code" => {
                let v = json(&run_ok(
                    bare(&["cache", "clean", "--code", "--json", "--cache-dir"]).arg(&root),
                ));
                assert_eq!(v["removed_count"], 0, "{v}");
            }
            "prune" => {
                let v = json(&run_ok(
                    bare(&[
                        "cache",
                        "prune",
                        "--max-bytes",
                        "0",
                        "--json",
                        "--cache-dir",
                    ])
                    .arg(&root),
                ));
                assert_eq!(v["removed_count"], 0, "{v}");
            }
            "gen" => {
                let out_rs = t.path().join(format!("out-{idx}.rs"));
                let mut cmd = bare(&["gen", "--cache-dir"]);
                cmd.arg(&root)
                    .arg(&tla)
                    .arg(tla.with_extension("cfg"))
                    .arg(&out_rs);
                run_ok(&mut cmd);
            }
            _ => unreachable!(),
        }

        assert!(
            witness.exists(),
            "{mode}: external lock file was deleted through symlinked models/"
        );
        assert!(
            layout(&root).join("models").is_symlink(),
            "{mode}: symlink at models/ was removed"
        );
    }
}

/// Warm direct-PTX cache hits refresh stale (>1h) mtimes so `cache prune` keeps recently used
/// kernels ahead of older unused kernels. On macOS `--gpu` always means Metal
#[cfg(not(target_os = "macos"))]
#[test]
fn ptx_warm_hit_refreshes_stale_mtime_for_lru_pruning() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "PtxLru", 3);

    let build_cmd = || {
        let mut cmd = bare(&["check", "--gpu", "--build-only", "--json", "--cache-dir"]);
        cmd.arg(&cache)
            .arg(&tla)
            .env("WARPSPEC_ARCH", "sm_120")
            .env("WARPSPEC_CUDA_BACKEND", "ptx")
            .env_remove("WARPSPEC_NO_GPU");
        cmd
    };

    let first = json(&run_ok(&mut build_cmd()));
    assert_eq!(first["result"], "built", "{first}");
    assert_eq!(first["cache"]["hit"], false, "{first}");
    let key = first["cache"]["key"].as_str().unwrap();
    let kernel = v1.join("ptx").join(format!("{key}.ptx"));
    assert!(kernel.is_file());

    // age the cached PTX by 2 days, then hit it warmly
    set_age(&kernel, 2 * DAY);
    let aged_mtime = std::fs::metadata(&kernel).unwrap().modified().unwrap();
    let second = json(&run_ok(&mut build_cmd()));
    assert_eq!(second["result"], "built", "{second}");
    assert_eq!(second["cache"]["hit"], true, "{second}");
    let refreshed_mtime = std::fs::metadata(&kernel).unwrap().modified().unwrap();
    assert!(
        refreshed_mtime > aged_mtime,
        "warm PTX hit left stale mtime unchanged"
    );

    // plant an unused kernel older than now (1 day ago) and prune by 1 byte below managed total
    let unused = write_aged(&v1, "ptx/11111111111111111111.ptx", 64, DAY);
    let cap = status_json(&cache, None)["managed_bytes"].as_u64().unwrap() - 1;
    let pruned = json(&run_ok(
        bare(&["cache", "prune", "--json", "--cache-dir"])
            .arg(&cache)
            .args(["--max-bytes", &cap.to_string()]),
    ));
    assert_eq!(pruned["removed_count"], 1, "{pruned}");
    assert!(kernel.exists(), "recently used PTX kernel was pruned");
    assert!(!unused.exists(), "older unused PTX kernel survived prune");

    // a kernel replaced by a symlink to a file outside the cache is never read or touched
    #[cfg(unix)]
    {
        let outside = t.path().join("outside.ptx");
        std::fs::rename(&kernel, &outside).unwrap();
        std::os::unix::fs::symlink(&outside, &kernel).unwrap();
        set_age(&outside, 2 * DAY);
        let old = std::fs::metadata(&outside).unwrap().modified().unwrap();
        let third = json(&run_ok(&mut build_cmd()));
        assert_eq!(third["result"], "built", "{third}");
        assert_eq!(
            third["cache"]["hit"], false,
            "a symlinked kernel was a hit: {third}"
        );
        assert_eq!(
            std::fs::metadata(&outside).unwrap().modified().unwrap(),
            old,
            "a PTX hit touched a file outside the cache"
        );
    }
}

/// A check on the default backend whose GPU probe waits until `go` exists, held open by the
/// debug build's `WARPSPEC_TEST_PROBE_GATE`, so the CPU's speculative generation runs, and has
/// finished, while the probe is still pending. `marker` appears once it waits. The zero-rustc
/// default backend never runs a compiler in its probe, so no mocked toolchain could hold it.
/// On macOS the default backend probes Metal, not CUDA, so nothing waits there
#[cfg(all(unix, not(target_os = "macos")))]
struct GatedProbe {
    child: std::process::Child,
    marker: PathBuf,
    go: PathBuf,
}

#[cfg(all(unix, not(target_os = "macos")))]
impl GatedProbe {
    /// The probe's `--threads`: TLC's workers are part of the input record's key, as
    /// `TLCGet("config").worker` reports them, so a warm-up the probe should hit runs with
    /// them too
    const THREADS: &str = "2";

    fn spawn(t: &Path, cache: &Path, tla: &Path) -> Self {
        let marker = t.join("probe-marker");
        let go = t.join("probe-go");
        let child = bare(&[
            "check",
            "--cpu-backend",
            "jit",
            "--threads",
            GatedProbe::THREADS,
            "--json",
            "--cache-dir",
        ])
        .arg(cache)
        .arg(tla)
        .env("WARPSPEC_TEST_PROBE_GATE", t)
        // once released, the probe finds no GPU on any machine, so the CPU takes the check
        .env("WARPSPEC_NO_GPU", "1")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
        let probe = Self { child, marker, go };
        let start = std::time::Instant::now();
        while !probe.marker.exists() && start.elapsed() < Duration::from_secs(10) {
            std::thread::sleep(Duration::from_millis(20));
        }
        assert!(probe.marker.exists(), "GPU probe gate was not reached");
        // give the speculative thread plenty of time to finish hashing and generating
        std::thread::sleep(Duration::from_millis(250));
        probe
    }

    /// Whether the check is still waiting on its probe
    fn pending(&mut self) -> bool {
        self.child.try_wait().unwrap().is_none()
    }

    /// Lets the probe fail, so the CPU takes the check, and returns its report
    fn release(self) -> Value {
        std::fs::write(&self.go, "").unwrap();
        let out = self.child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "speculative check failed: {}\n{}",
            stdout(&out),
            String::from_utf8_lossy(&out.stderr)
        );
        json(&out)
    }
}

/// Speculative CPU generation running beside a pending GPU probe must not write cache records
/// or run destructive eviction until the CPU path is actually selected
#[cfg(all(unix, not(target_os = "macos")))]
#[test]
fn speculative_generation_does_not_evict_while_gpu_probe_is_pending() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "SpecNoEvict", 3);

    // prewarm bundled/<hash>/ so the check starts directly with a warm bundled tree
    let out_rs = t.path().join("prewarm.rs");
    run_ok(
        bare(&["gen", "--cache-dir"])
            .arg(&cache)
            .arg(&tla)
            .arg(tla.with_extension("cfg"))
            .arg(&out_rs),
    );
    let stale = plant_bundled(&v1, "0000000000000000", 64, DAY);

    let mut probe = GatedProbe::spawn(t.path(), &cache, &tla);
    let stale_survived_probe = stale.exists();
    let inputs_clean_during_probe = !v1.join("inputs").exists();
    let still_running = probe.pending();
    let out = probe.release();
    assert_eq!(counts(&out).0, 3);
    assert!(
        still_running && stale_survived_probe && inputs_clean_during_probe,
        "speculative generation mutated or evicted the cache while the GPU probe was pending"
    );
    assert!(
        !stale.exists(),
        "stale tree should be evicted once the CPU path is actually selected"
    );
}

/// The one entry in `dir`
fn only_file(dir: &Path) -> PathBuf {
    let files: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(files.len(), 1, "{files:?}");
    files.into_iter().next().unwrap()
}

fn mtime(path: &Path) -> SystemTime {
    std::fs::symlink_metadata(path).unwrap().modified().unwrap()
}

/// A warm check on the default backend reuses the generator's remembered digest and input record
/// through its speculative CPU generation; once the CPU path is selected both are refreshed in
/// the least recently used order, as a `--cpu` check refreshes them. Only Unix remembers digests
#[cfg(unix)]
#[test]
fn default_backend_adoption_refreshes_the_digest_memo_and_record() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "MemoLru", 4);
    run_ok(&mut check_cmd(&tla, &cache));
    let memo = only_file(&v1.join("digests"));
    let record = only_file(&v1.join("inputs"));
    set_age(&memo, 2 * DAY);
    set_age(&record, 2 * DAY);
    let (memo_old, record_old) = (mtime(&memo), mtime(&record));

    let mut cmd = bare(&["check", "--cpu-backend", "jit", "--json", "--cache-dir"]);
    cmd.arg(&cache).arg(&tla).env("WARPSPEC_NO_GPU", "1");
    let out = json(&run_ok(&mut cmd));
    assert_eq!(counts(&out).0, 4);
    assert_eq!(out["cache"]["inputs_hit"], true, "{out}");
    assert_eq!(out["cache"]["hit"], true, "{out}");
    assert!(
        mtime(&memo) > memo_old,
        "the adopted digest memo kept its old time"
    );
    assert!(
        mtime(&record) > record_old,
        "the adopted record kept its old time"
    );
}

/// A speculative lookup reads the digest memo and input record without refreshing them; the
/// refresh comes only once the CPU path is selected, so a discarded speculation leaves no trace
#[cfg(all(unix, not(target_os = "macos")))]
#[test]
fn a_speculative_lookup_refreshes_nothing_until_it_is_adopted() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "SpecMemo", 3);
    run_ok(check_cmd(&tla, &cache).args(["--threads", GatedProbe::THREADS]));
    let memo = only_file(&v1.join("digests"));
    let record = only_file(&v1.join("inputs"));
    set_age(&memo, 2 * DAY);
    set_age(&record, 2 * DAY);
    let (memo_old, record_old) = (mtime(&memo), mtime(&record));

    let mut probe = GatedProbe::spawn(t.path(), &cache, &tla);
    let untouched_while_pending = mtime(&memo) == memo_old && mtime(&record) == record_old;
    let still_running = probe.pending();
    let out = probe.release();
    assert_eq!(counts(&out).0, 3);
    assert_eq!(out["cache"]["inputs_hit"], true, "{out}");
    assert!(
        still_running && untouched_while_pending,
        "a speculative lookup refreshed the cache before the CPU path was selected"
    );
    assert!(
        mtime(&memo) > memo_old,
        "the adopted digest memo kept its old time"
    );
    assert!(
        mtime(&record) > record_old,
        "the adopted record kept its old time"
    );
}

/// A warm hit reads and refreshes only regular files of the cache: a record, digest memo or
/// compiled model replaced by a symlink to a file outside the cache is refused, and the file it
/// points at keeps its contents and time
#[cfg(unix)]
#[test]
fn warm_hits_never_touch_files_outside_the_cache_through_symlinks() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "SymHit", 4);
    run_ok(&mut check_cmd(&tla, &cache));
    let outside = t.path().join("outside");
    std::fs::create_dir_all(&outside).unwrap();
    let mut planted = Vec::new();
    for area in ["inputs", "digests", "code"] {
        let entry = std::fs::read_dir(v1.join(area))
            .unwrap()
            .map(|e| e.unwrap().path())
            .find(|p| p.file_name().unwrap() != "write.lock")
            .unwrap_or_else(|| panic!("no entry in {area}/"));
        let target = outside.join(entry.file_name().unwrap());
        std::fs::rename(&entry, &target).unwrap();
        std::os::unix::fs::symlink(&target, &entry).unwrap();
        set_age(&target, 2 * DAY);
        planted.push((
            target.clone(),
            std::fs::read(&target).unwrap(),
            mtime(&target),
        ));
    }

    let out = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&out).0, 4);
    assert_eq!(out["cache"]["inputs_hit"], false, "{out}");
    for (target, bytes, old) in planted {
        assert_eq!(mtime(&target), old, "a hit touched {}", target.display());
        assert_eq!(
            std::fs::read(&target).unwrap(),
            bytes,
            "{}",
            target.display()
        );
    }
}

/// A check holds `cache.lock` shared from start to finish, so no other session trims while it
/// runs, and evicts nothing itself until it is done: a module, record or runtime tree it found
/// at the start is still there when it reads it
#[cfg(unix)]
#[test]
fn nothing_is_evicted_until_the_session_that_wrote_ends() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    run_ok(&mut check_cmd(&spec(t.path(), "Seed", 3), &cache));
    let active_hash = only_file(&v1.join("bundled"))
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    // an unused active build directory over the default cap, and a stale bundled tree
    let active_target = plant_host_target(&v1, &active_hash, 140 << 20, DAY);
    let stale = plant_bundled(&v1, "0000000000000000", 64, DAY);

    let marker = t.path().join("gen-marker");
    let go = t.path().join("gen-go");
    let gated = t.path().join("Gated.tla");
    std::fs::write(
        &gated,
        format!(
            "---- MODULE Gated ----\nEXTENDS Naturals, IOUtils\nASSUME IOExec(<<\"/bin/sh\", \"-c\", \"touch '{}' && while [ ! -e '{}' ]; do sleep 0.02; done\">>).exitValue = 0\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\nInRange == x < 5\n====\n",
            marker.display(),
            go.display(),
        ),
    )
    .unwrap();
    std::fs::write(
        t.path().join("Gated.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT InRange\n",
    )
    .unwrap();
    let child = check_cmd(&gated, &cache)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    while !marker.exists() && start.elapsed() < Duration::from_secs(10) {
        std::thread::sleep(Duration::from_millis(20));
    }
    assert!(marker.exists(), "generator gate was not reached");

    let probe = File::options()
        .write(true)
        .open(v1.join("cache.lock"))
        .unwrap();
    let held = matches!(probe.try_lock(), Err(std::fs::TryLockError::WouldBlock));
    drop(probe);
    let kept_mid_run = stale.exists() && active_target.exists();
    std::fs::write(&go, "").unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "gated check failed: {}\n{}",
        stdout(&out),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(counts(&json(&out)).0, 5);
    assert!(held, "a running check did not hold cache.lock shared");
    assert!(kept_mid_run, "a check evicted entries before it was done");
    assert!(!stale.exists(), "the trim at the end kept a stale tree");
    assert!(
        !active_target.exists(),
        "a JIT check's trim kept the unused build directory over the cap"
    );
}

/// `--no-cache` builds in scratch space and keeps nothing it builds, so even when it must
/// reinstall the bundled modules under a cap of 0 it never evicts what earlier checks cached
#[test]
fn no_cache_never_evicts_what_earlier_checks_cached() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "Bypass", 4);
    let warm = json(&run_ok(&mut check_cmd(&tla, &cache)));
    let model = PathBuf::from(warm["cache"]["dir"].as_str().unwrap()).join("model.rs");
    assert!(model.is_file());
    let record = only_file(&v1.join("inputs"));
    let old = write_aged(&v1, "models/12121212121212121212/model.rs", 4096, 10 * DAY);
    // a cache restored without its bundled modules, which the bypass check installs again
    std::fs::rename(v1.join("bundled"), t.path().join("bundled-aside")).unwrap();

    let out = json(&run_ok(
        check_cmd(&tla, &cache)
            .arg("--no-cache")
            .env("WARPSPEC_CACHE_MAX", "0"),
    ));
    assert_eq!(counts(&out).0, 4);
    assert!(
        v1.join("bundled").is_dir(),
        "the bundled modules were not reinstalled"
    );
    for kept in [&model, &record, &old] {
        assert!(kept.exists(), "--no-cache evicted {}", kept.display());
    }
}

const TAG: &str = "Signature: 8a477f597d28d172789f06886806bc55\n";

/// A legacy `target/` laid out as a runner build of warpspec's `tla-gpu-host` left it, under
/// both cargo's per-crate layouts and a target-triple directory
fn legacy_target(cache: &Path) -> PathBuf {
    for (rel, text) in [
        ("target/CACHEDIR.TAG", TAG),
        ("target/.rustc_info.json", "{}"),
        ("target/release/.cargo-lock", ""),
        ("target/release/tla-gpu-host", "runner"),
        ("target/release/tla-gpu-host.d", "dep-info"),
        ("target/release/libtla_gpu_host.rlib", "rlib"),
        ("target/release/deps/libserde-0123456789abcdef.rlib", "rlib"),
        (
            "target/release/build/serde-0123456789abcdef/out/private.rs",
            "x",
        ),
        (
            "target/release/build/addr2line/8b395c7b758068d3/output",
            "x",
        ),
        (
            "target/release/.fingerprint/tla-gpu-host-0123456789abcdef/bin-tla-gpu-host",
            "x",
        ),
        (
            "target/release/incremental/tla_gpu_host-1swm8omqczj0c/s-abc/dep-graph.bin",
            "x",
        ),
        (
            "target/x86_64-unknown-linux-gnu/release/tla-gpu-host",
            "runner",
        ),
    ] {
        let path = cache.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, text).unwrap();
        set_age(&path, DAY);
    }
    std::fs::create_dir_all(cache.join("target/release/examples")).unwrap();
    cache.join("target")
}

fn prune_json(cache: &Path, dry_run: bool) -> Value {
    let mut cmd = bare(&[
        "cache",
        "prune",
        "--max-bytes",
        "0",
        "--json",
        "--cache-dir",
    ]);
    cmd.arg(cache);
    if dry_run {
        cmd.arg("--dry-run");
    }
    json(&run_ok(&mut cmd))
}

fn lists(prune: &Value, path: &Path) -> bool {
    prune["removed"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| Path::new(r["path"].as_str().unwrap()) == path)
}

/// A legacy `target/` that is wholly a warpspec runner build is build data, removed as one unit
#[test]
fn a_whole_legacy_target_is_build_data() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let target = legacy_target(&v1);
    assert!(lists(&prune_json(&cache, true), &target));
    assert!(target.exists(), "a dry run removed the tree");
    assert!(lists(&prune_json(&cache, false), &target));
    assert!(!target.exists(), "prune kept a legacy runner build");
}

/// One file or directory cargo did not write in a warpspec build, anywhere in a legacy
/// `target/`, makes the whole tree foreign: trimming, `cache prune` (dry run or not) and
/// `cache clean --target` all keep it
#[test]
fn a_mixed_legacy_target_is_foreign_to_trim_prune_and_clean() {
    let t = tempfile::tempdir().unwrap();
    let tla = spec(t.path(), "Mixed", 3);
    let mut witnesses: Vec<&str> = vec![
        "target/release/keep.txt",
        "target/x86_64-unknown-linux-gnu/release/keep.txt",
        "target/x86_64-unknown-linux-gnu/release/Limits.tla",
        "target/x86_64-unknown-linux-gnu/keep.txt",
        "target/release/deps/Limits.tla",
        "target/release/build/serde-0123456789abcdef/out/Limits.tla",
        "target/release/Limits/x",
        "target/tmp/keep.txt",
        "target/debug/tla-gpu-host",
        "target/keep.txt",
    ];
    if cfg!(unix) {
        witnesses.push("target/release/link");
    }
    for (idx, witness) in witnesses.into_iter().enumerate() {
        let cache = t.path().join(format!("cache-{idx}"));
        let v1 = layout(&cache);
        let target = legacy_target(&v1);
        let path = v1.join(witness);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        #[cfg(unix)]
        if witness.ends_with("link") {
            std::os::unix::fs::symlink(t.path(), &path).unwrap();
        }
        if !path.exists() {
            std::fs::write(&path, "---- MODULE Limits ----\nBound == 1\n====\n").unwrap();
        }

        assert!(
            !lists(&prune_json(&cache, true), &target),
            "{witness}: dry run"
        );
        prune_json(&cache, false);
        assert!(path.exists(), "{witness}: prune removed it");
        run_ok(bare(&["cache", "clean", "--target", "--json", "--cache-dir"]).arg(&cache));
        assert!(path.exists(), "{witness}: clean --target removed it");
        let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
        assert_eq!(counts(&out).0, 3);
        assert!(path.exists(), "{witness}: a check's trim removed it");
        assert!(
            v1.join("target/release/tla-gpu-host").exists(),
            "{witness}: part of the mixed tree was removed"
        );
    }
}

/// The false pass a mixed legacy `target/` once caused: a check given `--lib` paths whose first
/// holds `Limits.tla` inside the cache's `target/` must load that module, as TLC does, and
/// report the violation it leads to, however small the cap
#[test]
fn a_module_in_a_mixed_legacy_target_is_the_one_a_check_loads() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    legacy_target(&v1);
    let primary = v1.join("target/x86_64-unknown-linux-gnu/release");
    let limits = primary.join("Limits.tla");
    std::fs::write(&limits, "---- MODULE Limits ----\nBound == 1\n====\n").unwrap();
    let fallback = t.path().join("fallback");
    std::fs::create_dir_all(&fallback).unwrap();
    std::fs::write(
        fallback.join("Limits.tla"),
        "---- MODULE Limits ----\nBound == 4\n====\n",
    )
    .unwrap();
    let tla = t.path().join("MixedLib.tla");
    std::fs::write(
        &tla,
        "---- MODULE MixedLib ----\nEXTENDS Naturals, Limits\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\nInv == x < Bound\n====\n",
    )
    .unwrap();
    std::fs::write(
        t.path().join("MixedLib.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();

    for cap in ["128M", "0"] {
        let out = check_cmd(&tla, &cache)
            .args(["--cache-max", cap, "--lib"])
            .arg(&primary)
            .arg("--lib")
            .arg(&fallback)
            .output()
            .unwrap();
        let v = json(&out);
        // TLC: exit 12, Inv violated by the trace x = 0, x = 1
        assert_eq!(out.status.code(), Some(12), "cap {cap}: {v}");
        assert_eq!(v["result"], "violation", "cap {cap}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "cap {cap}: {v}");
        assert_eq!(
            v["trace"].as_array().map(Vec::len),
            Some(2),
            "cap {cap}: {v}"
        );
        assert!(limits.exists(), "cap {cap}: the check's module was deleted");
    }
}

/// A user's `Bounds.tla` inside `$cache/targets/<16-hex>/` (used via `--lib`), or inside any other
/// hex-named cache directory (`targets/`, `target-oxide/`, `runtime/`, `bundled/`, `models/`,
/// `tmp/`, `spill/`), must never be deleted by session-end trim (under either the default 128 MiB
/// cap or `--cache-max 0`), `cache prune`, or `cache clean`
#[test]
fn foreign_tree_in_targets_and_other_cache_areas_survives_trim_prune_and_clean() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let lib = v1.join("targets/0123456789abcdef");
    std::fs::create_dir_all(&lib).unwrap();
    let bounds = lib.join("Bounds.tla");
    std::fs::write(&bounds, "---- MODULE Bounds ----\nLimit == 3\n====\n").unwrap();
    set_age(&bounds, 2 * DAY);

    // also plant foreign files inside genuine-looking trees across every cache area
    let mixed_target = plant_host_target(&v1, "fedcba9876543210", 128, 2 * DAY);
    let mixed_target_tla = write_aged(
        &v1,
        "targets/fedcba9876543210/release/Bounds.tla",
        32,
        2 * DAY,
    );
    let mixed_oxide = plant_oxide_target(&v1, "sm_120", 128, 2 * DAY);
    let mixed_oxide_tla = write_aged(&v1, "target-oxide/sm_120/Bounds.tla", 32, 2 * DAY);
    let mixed_runtime = plant_runtime(&v1, "1111111111111111", 64, 2 * DAY);
    let mixed_runtime_tla = write_aged(&v1, "runtime/1111111111111111/Bounds.tla", 32, 2 * DAY);
    let mixed_bundled = plant_bundled(&v1, "2222222222222222", 64, 2 * DAY);
    let mixed_bundled_tla = write_aged(
        &v1,
        "bundled/2222222222222222/gen/modules/Bounds.tla",
        32,
        2 * DAY,
    );
    let mixed_model = write_aged(&v1, "models/1234567890abcdef1234/model.rs", 64, 2 * DAY);
    let mixed_model_tla = write_aged(&v1, "models/1234567890abcdef1234/Bounds.tla", 32, 2 * DAY);

    let counter = t.path().join("Counter.tla");
    std::fs::write(
        &counter,
        "---- MODULE Counter ----\nEXTENDS Integers, Bounds\nVARIABLE x\nInit == x = 0\nNext == IF x < Limit THEN x' = x + 1 ELSE UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(t.path().join("Counter.cfg"), "INIT Init\nNEXT Next\n").unwrap();

    // run 1 and run 2 under default 128 MiB cap, then run 3 under --cache-max 0: all match TLC (4/5/4)
    for (label, extra_args) in [
        ("default run 1", &[][..]),
        ("default run 2", &[][..]),
        ("zero cap run 3", &["--cache-max", "0"][..]),
    ] {
        let out = json(&run_ok(
            check_cmd(&counter, &cache)
                .arg("--lib")
                .arg(&lib)
                .args(extra_args),
        ));
        assert_eq!(out["result"], "ok", "{label}: {out}");
        assert_eq!(counts(&out), (4, 5, 4), "{label}: {out}");
        assert!(bounds.is_file(), "{label}: Bounds.tla in targets/ deleted");
    }

    // prune --max-bytes 0 and clean --all must also leave every foreign/mixed tree intact
    prune_json(&cache, false);
    run_ok(bare(&["cache", "clean", "--all", "--json", "--cache-dir"]).arg(&cache));
    for kept in [
        &bounds,
        &mixed_target,
        &mixed_target_tla,
        &mixed_oxide,
        &mixed_oxide_tla,
        &mixed_runtime,
        &mixed_runtime_tla,
        &mixed_bundled,
        &mixed_bundled_tla,
        &mixed_model,
        &mixed_model_tla,
    ] {
        assert!(
            kept.exists(),
            "foreign or mixed cache tree was deleted: {}",
            kept.display()
        );
    }
}

/// Plants, directly under the cache directory `cache`, what a release before the layout (0.2.1)
/// leaves there: trees of its runtime, bundled modules, runner build, a model, its record,
/// compiled code, a kernel and a digest memo, last modified `ago`
fn plant_legacy_release(cache: &Path, ago: Duration) -> Vec<PathBuf> {
    vec![
        plant_runtime(cache, "0000000000000000", 4096, ago),
        plant_bundled(cache, "0000000000000000", 4096, ago),
        plant_legacy_host_target(cache, "0000000000000000", 8192, ago),
        write_aged(cache, "models/aaaaaaaaaaaaaaaaaaaa/model.rs", 4096, ago),
        write_aged(cache, &format!("inputs/{}.json", "a".repeat(64)), 512, ago),
        write_aged(
            cache,
            &format!("code/0000000000000000-{}.wscode", "a".repeat(40)),
            4096,
            ago,
        ),
        write_aged(cache, "ptx/44444444444444444444.ptx", 1024, ago),
        write_aged(cache, &format!("digests/{}", "e".repeat(32)), 64, ago),
        write_aged(cache, "tmp/gen-123-456-0/model.rs", 64, ago),
    ]
}

/// A release before the layout (0.2.1) takes no `cache.lock` and reads a warm `bundled/`,
/// `runtime/`, `models/` or `targets/` tree with no lock and no timestamp update, so no lock
/// proves it has stopped reading one. Everything it wrote sits outside the layout, which no trim
/// or prune looks at, under the default cap or `--cache-max 0`; what changed within the grace
/// period stays after a check too, and `cache clean` removes it, once none of the locks such a
/// release builds under is held
#[test]
fn legacy_entries_outside_the_layout_are_never_trimmed_or_pruned() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let legacy = plant_legacy_release(&cache, 2 * DAY);
    let legacy_bytes = status_json(&cache, None)["legacy_bytes"].as_u64().unwrap();
    assert!(legacy_bytes > 25_000, "{legacy_bytes}");
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        1024,
        30 * DAY,
    );
    stamp_nvrtc(&cache.join("nvrtc/12.9.86-linux-x86_64"));
    let stale_layout_model = write_aged(&v1, "models/bbbbbbbbbbbbbbbbbbbb/model.rs", 4096, DAY);

    let first = spec(t.path(), "BesideLegacyDefault", 4);
    assert_eq!(counts(&json(&run_ok(&mut check_cmd(&first, &cache)))).0, 4);
    let second = spec(t.path(), "BesideLegacyZero", 5);
    let out = json(&run_ok(
        check_cmd(&second, &cache).args(["--cache-max", "0"]),
    ));
    assert_eq!(counts(&out).0, 5);
    assert!(
        !stale_layout_model.exists(),
        "the trim kept an unused model in the layout"
    );
    for kept in &legacy {
        assert!(kept.exists(), "the trim removed {}", kept.display());
    }
    // the trim reads nothing outside the layout, so the legacy trees keep their times too
    assert!(
        legacy
            .iter()
            .all(|p| SystemTime::now().duration_since(mtime(p)).unwrap() > DAY),
        "the trim touched a legacy tree"
    );

    let st = status_json(&cache, None);
    assert_eq!(st["legacy_bytes"], legacy_bytes, "{st}");
    assert_eq!(
        st["total_bytes"].as_u64().unwrap(),
        st["managed_bytes"].as_u64().unwrap()
            + st["non_evicted_bytes"].as_u64().unwrap()
            + legacy_bytes,
        "{st}"
    );
    let legacy_areas: Vec<&str> = st["legacy_areas"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["name"].as_str().unwrap())
        .collect();
    for area in [
        "models", "code", "build", "runtime", "kernels", "digests", "scratch",
    ] {
        assert!(legacy_areas.contains(&area), "{area}: {st}");
    }
    assert!(
        st["legacy_areas"]
            .as_array()
            .unwrap()
            .iter()
            .all(|a| a["managed"] == false),
        "{st}"
    );

    let pruned = prune_json(&cache, false);
    assert_eq!(pruned["refused"], Value::Null, "{pruned}");
    for kept in &legacy {
        assert!(kept.exists(), "prune removed {}", kept.display());
    }

    // an older release building or installing keeps what it wrote from `cache clean` too
    for lock_rel in [
        "build.lock",
        "runtime-0000000000000000.lock",
        "code/write.lock",
    ] {
        let lock = File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(cache.join(lock_rel))
            .unwrap();
        lock.lock().unwrap();
        let o = bare(&["cache", "clean", "--legacy", "--json", "--cache-dir"])
            .arg(&cache)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{lock_rel}: {}", stdout(&o));
        let v = json(&o);
        assert_eq!(v["removed_count"], 0, "{lock_rel}: {v}");
        assert!(
            v["refused"].as_str().unwrap().contains("older warpspec"),
            "{lock_rel}: {v}"
        );
        for kept in &legacy {
            assert!(
                kept.exists(),
                "{lock_rel}: clean removed {}",
                kept.display()
            );
        }
        drop(lock);
    }

    // once none is held, `cache clean --legacy` removes only what older releases wrote
    let layout_bundled = only_file(&v1.join("bundled"));
    let v = json(&run_ok(
        bare(&["cache", "clean", "--legacy", "--json", "--cache-dir"]).arg(&cache),
    ));
    assert_eq!(v["legacy_only"], true, "{v}");
    assert_eq!(v["removed_count"], legacy.len() as u64, "{v}");
    for gone in &legacy {
        assert!(!gone.exists(), "clean --legacy kept {}", gone.display());
    }
    assert!(
        layout_bundled.is_dir(),
        "clean --legacy removed the layout's bundled modules"
    );
    assert!(nvrtc.exists(), "clean --legacy removed nvrtc/");
    for lock in [
        "build.lock",
        "runtime-0000000000000000.lock",
        "code/write.lock",
    ] {
        assert!(cache.join(lock).exists(), "clean removed {lock}");
    }
    assert_eq!(status_json(&cache, None)["legacy_bytes"], 0);
}

/// Holds `rel` under the cache directory `cache` exclusively, as an older release building or
/// installing there would, until the returned file is dropped
fn hold_lock(cache: &Path, rel: &str) -> File {
    let lock = File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(cache.join(rel))
        .unwrap();
    lock.lock().unwrap();
    lock
}

/// A check that wrote to the cache sweeps, after its trim, what releases before the layout
/// wrote once nothing under it has changed for the grace period (7 days), and only while it
/// holds every lock such a release builds or installs under. Entries changed within the grace
/// period, foreign files under the cache directory, `nvrtc/` and the layout stay, a `--no-cache`
/// check sweeps nothing, and the check's verdict is the same whatever the sweep does. `cache
/// clean --legacy` still removes a fresh legacy entry at once
#[test]
fn a_check_sweeps_legacy_entries_unchanged_for_the_grace_period() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let expired = plant_legacy_release(&cache, 30 * DAY);
    let fresh = write_aged(&cache, "models/bbbbbbbbbbbbbbbbbbbb/model.rs", 4096, DAY);
    let foreign = [
        write_aged(&cache, "notes.txt", 64, 30 * DAY),
        write_aged(&cache, "models/notes.txt", 64, 30 * DAY),
        // a model directory holding a module is a user's, not warpspec's
        write_aged(&cache, "models/cccccccccccccccccccc/model.rs", 64, 30 * DAY),
        write_aged(&cache, "models/cccccccccccccccccccc/Spec.tla", 64, 30 * DAY),
    ];
    let nvrtc = write_aged(
        &cache,
        "nvrtc/12.9.86-linux-x86_64/lib/libnvrtc.so",
        1024,
        30 * DAY,
    );
    stamp_nvrtc(&cache.join("nvrtc/12.9.86-linux-x86_64"));
    let layout_model = write_aged(&v1, "models/dddddddddddddddddddd/model.rs", 64, 30 * DAY);

    let st = status_json(&cache, None);
    assert_eq!(st["legacy_grace_days"], 7, "{st}");
    assert_eq!(
        st["legacy_bytes"].as_u64().unwrap(),
        st["legacy_expired_bytes"].as_u64().unwrap() + 4096,
        "{st}"
    );
    assert!(st["legacy_fresh_until"]["utc"].is_string(), "{st}");
    let text = stdout(&run_ok(
        bare(&["cache", "status", "--cache-dir"]).arg(&cache),
    ));
    assert!(text.contains("unchanged for 7 days"), "{text}");

    // an older release building, or holding the cache directory's own `cache.lock`, keeps
    // everything it wrote, and the check passes as it would without the sweep
    for (n, rel) in [(3, "cache.lock"), (4, "build.lock")] {
        let lock = hold_lock(&cache, rel);
        let tla = spec(t.path(), &format!("LegacyLocked{n}"), n);
        assert_eq!(
            counts(&json(&run_ok(&mut check_cmd(&tla, &cache)))).0,
            n as u64
        );
        for kept in &expired {
            assert!(kept.exists(), "{rel}: the sweep removed {}", kept.display());
        }
        drop(lock);
    }
    // a `--no-cache` check never sweeps
    let tla = spec(t.path(), "LegacyBypass", 5);
    let out = json(&run_ok(check_cmd(&tla, &cache).arg("--no-cache")));
    assert_eq!(counts(&out).0, 5);
    for kept in &expired {
        assert!(kept.exists(), "--no-cache swept {}", kept.display());
    }

    let tla = spec(t.path(), "LegacyFree", 6);
    assert_eq!(counts(&json(&run_ok(&mut check_cmd(&tla, &cache)))).0, 6);
    for gone in &expired {
        assert!(!gone.exists(), "the sweep kept {}", gone.display());
    }
    assert!(
        !cache.join("targets").exists(),
        "the sweep kept an empty targets/"
    );
    for kept in foreign.iter().chain([&fresh, &nvrtc, &layout_model]) {
        assert!(kept.exists(), "the sweep removed {}", kept.display());
    }
    for lock in ["cache.lock", "build.lock"] {
        assert!(cache.join(lock).is_file(), "the sweep removed {lock}");
    }
    let st = status_json(&cache, None);
    assert_eq!(st["legacy_bytes"], 4096, "{st}");
    assert_eq!(st["legacy_expired_bytes"], 0, "{st}");

    let v = json(&run_ok(
        bare(&["cache", "clean", "--legacy", "--json", "--cache-dir"]).arg(&cache),
    ));
    assert_eq!(v["removed_count"], 1, "{v}");
    assert!(!fresh.exists(), "clean --legacy kept a fresh legacy model");
    for kept in foreign.iter().chain([&nvrtc, &layout_model]) {
        assert!(kept.exists(), "clean --legacy removed {}", kept.display());
    }
    let st = status_json(&cache, None);
    assert_eq!(st["legacy_bytes"], 0, "{st}");
    assert_eq!(st["legacy_fresh_until"], Value::Null, "{st}");
}

/// A `code/` that is a symlink to a directory outside the cache, in the layout or where releases
/// before it wrote, is a foreign entry, not an I/O error: `cache status`, `cache prune`, `cache
/// clean --models`, `cache clean --legacy` and the trim at the end of a check all carry on with
/// the other areas and leave the symlink and everything behind it untouched
#[cfg(unix)]
#[test]
fn a_symlinked_code_area_is_skipped_by_status_prune_clean_and_trim() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let tla = spec(t.path(), "ForeignCode", 4);
    for under_layout in [true, false] {
        let label = if under_layout { "layout" } else { "legacy" };
        let cache = t.path().join(format!("cache-{label}"));
        let v1 = layout(&cache);
        let area_parent = if under_layout { &v1 } else { &cache };
        std::fs::create_dir_all(area_parent).unwrap();
        let external = t.path().join(format!("external-{label}"));
        std::fs::create_dir_all(&external).unwrap();
        let theirs = write_aged(&external, "write.lock", 6, 2 * DAY);
        let theirs_code = write_aged(
            &external,
            &format!("0000000000000000-{}.wscode", "b".repeat(40)),
            64,
            2 * DAY,
        );
        let before: Vec<SystemTime> = [&theirs, &theirs_code].map(|p| mtime(p)).to_vec();
        symlink(&external, area_parent.join("code")).unwrap();
        let model_rel = "models/aaaaaaaaaaaaaaaaaaaa/model.rs";
        let plant = || write_aged(area_parent, model_rel, 16, 2 * DAY);

        let st = status_json(&cache, None);
        let other = st["areas"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["name"] == "other")
            .unwrap_or_else(|| panic!("{label}: no other area: {st}"));
        assert_eq!(other["entries"], 1, "{label}: {st}");

        let model = area_parent.join(model_rel);
        let mut checks = vec![(
            "clean --models",
            bare(&["cache", "clean", "--models", "--json", "--cache-dir"]),
        )];
        if under_layout {
            checks.push((
                "prune --max-bytes 0",
                bare(&[
                    "cache",
                    "prune",
                    "--max-bytes",
                    "0",
                    "--json",
                    "--cache-dir",
                ]),
            ));
        } else {
            checks.push((
                "clean --legacy",
                bare(&["cache", "clean", "--legacy", "--json", "--cache-dir"]),
            ));
        }
        for (what, mut cmd) in checks {
            plant();
            let v = json(&run_ok(cmd.arg(&cache)));
            assert_eq!(v["refused"], Value::Null, "{label} {what}: {v}");
            assert_eq!(v["failed"], serde_json::json!([]), "{label} {what}: {v}");
            assert_eq!(v["removed_count"], 1, "{label} {what}: {v}");
            assert!(!model.exists(), "{label} {what}: kept the model");
        }

        // the trim at the end of a check removes an unused model in the layout beside it
        let unused = write_aged(&v1, model_rel, 16, 2 * DAY);
        let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
        assert_eq!(counts(&out), (4, 5, 4), "{label}: {out}");
        assert!(!unused.exists(), "{label}: the trim kept an unused model");

        assert!(
            area_parent.join("code").is_symlink(),
            "{label}: the symlink was removed"
        );
        let entries: Vec<PathBuf> = std::fs::read_dir(&external)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        assert_eq!(entries.len(), 2, "{label}: {entries:?}");
        assert_eq!(std::fs::read(&theirs).unwrap(), b"aaaaaa", "{label}");
        assert_eq!(
            [&theirs, &theirs_code].map(|p| mtime(p)).to_vec(),
            before,
            "{label}: a file behind the symlink was touched"
        );
    }
}

/// Symlinked intermediate cache directories (`models/`, `inputs/`, `digests/`, `code/`, `ptx/`,
/// `cuda/`) never let warpspec read, touch, write or delete files outside the cache
#[cfg(unix)]
#[test]
fn symlinked_cache_area_directories_never_read_touch_or_mutate_outside_files() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let warm = t.path().join("warm");
    let tla = spec(t.path(), "SymArea", 4);
    run_ok(&mut check_cmd(&tla, &warm));

    // copy warmed records/digests/code into an external directory and age them past 1 hour
    let external = t.path().join("external");
    for area in ["inputs", "digests", "code"] {
        let src_dir = layout(&warm).join(area);
        let dst_dir = external.join(area);
        std::fs::create_dir_all(&dst_dir).unwrap();
        for entry in std::fs::read_dir(&src_dir).unwrap() {
            let entry = entry.unwrap();
            if entry.file_type().unwrap().is_file() {
                let dst = dst_dir.join(entry.file_name());
                std::fs::copy(entry.path(), &dst).unwrap();
                set_age(&dst, 2 * DAY);
            }
        }
    }
    let before: Vec<(PathBuf, SystemTime)> = ["inputs", "digests", "code"]
        .into_iter()
        .flat_map(|area| {
            std::fs::read_dir(external.join(area))
                .unwrap()
                .map(|e| {
                    let p = e.unwrap().path();
                    let m = mtime(&p);
                    (p, m)
                })
                .collect::<Vec<_>>()
        })
        .collect();
    assert!(!before.is_empty());

    // plant symlinks for inputs/, digests/, and code/ pointing into external/
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    std::fs::create_dir_all(&v1).unwrap();
    for area in ["inputs", "digests", "code"] {
        symlink(external.join(area), v1.join(area)).unwrap();
    }

    // run a check: because inputs/ is a symlink, recording fails or skips, and NO external file
    // may be read as a hit, touched, overwritten or deleted
    let _ = check_cmd(&tla, &cache).output().unwrap();
    for (path, old_mtime) in &before {
        assert!(
            path.is_file(),
            "external file was deleted through symlinked area dir: {}",
            path.display()
        );
        assert_eq!(
            mtime(path),
            *old_mtime,
            "external file mtime was mutated through symlinked area dir: {}",
            path.display()
        );
    }
}

/// A hand-crafted `v1/targets/<hash>/` without warpspec's `.warpspec-target` marker (even with
/// `CACHEDIR.TAG` and `release/tla-gpu-host`), or any target directory holding a foreign file such
/// as `release/build/<crate>/out/notes.txt`, is classified as `other` and survives `--cache-max
/// 0`, `cache prune --max-bytes 0`, and `cache clean --all`
#[test]
fn foreign_build_without_marker_or_with_foreign_out_file_survives_trim_prune_and_clean() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);

    // exact repro from review-cases.sh: markerless v1/targets/0123456789abcdef with out/notes.txt
    let target = v1.join("targets/0123456789abcdef");
    std::fs::create_dir_all(target.join("release/build/proc-macro2-0123456789abcdef/out")).unwrap();
    std::fs::write(target.join("CACHEDIR.TAG"), TAG).unwrap();
    std::fs::write(target.join("release/tla-gpu-host"), b"").unwrap();
    let notes = target.join("release/build/proc-macro2-0123456789abcdef/out/notes.txt");
    std::fs::write(&notes, "review fixture notes\n").unwrap();

    // markerless v1/targets/1111111111111111 with ONLY CACHEDIR.TAG + release/tla-gpu-host
    let markerless_bin = plant_legacy_host_target(&v1, "1111111111111111", 64, 2 * DAY);

    // marked v1/targets/2222222222222222 WITH a foreign out/notes.txt
    let _marked_bin = plant_host_target(&v1, "2222222222222222", 64, 2 * DAY);
    let marked_notes = write_aged(
        &v1,
        "targets/2222222222222222/release/build/proc-macro2-0123456789abcdef/out/notes.txt",
        21,
        2 * DAY,
    );

    // legacy v1/target/ WITH a foreign out/notes.txt
    let _legacy = legacy_target(&v1);
    let legacy_notes = write_aged(
        &v1,
        "target/release/build/proc-macro2-0123456789abcdef/out/notes.txt",
        21,
        2 * DAY,
    );

    let st = status_json(&cache, None);
    assert_eq!(
        st["managed_bytes"], 0,
        "foreign targets counted as managed: {st}"
    );
    let other = st["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .expect("foreign build targets reported under other");
    assert_eq!(other["entries"], 4, "{st}");

    let tla = spec(t.path(), "ForeignBuildCheck", 4);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 4, "{out}");

    prune_json(&cache, false);
    run_ok(bare(&["cache", "clean", "--all", "--json", "--cache-dir"]).arg(&cache));

    for kept in [&notes, &markerless_bin, &marked_notes, &legacy_notes] {
        assert!(
            kept.is_file(),
            "foreign build file was deleted: {}",
            kept.display()
        );
    }
    assert_eq!(
        std::fs::read_to_string(&notes).unwrap(),
        "review fixture notes\n"
    );
}

/// Replacing `<model_dir>/source.txt` with a symlink to an external file must never follow the
/// symlink or overwrite the external file on a warm `warpspec check`
#[cfg(unix)]
#[test]
fn symlinked_model_source_txt_never_overwrites_outside_file_on_warm_check() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let tla = spec(t.path(), "SymSource", 4);

    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");
    let model_dir = PathBuf::from(first["cache"]["dir"].as_str().unwrap());

    let notes = t.path().join("symlink-model-notes.txt");
    std::fs::write(&notes, "review fixture notes\n").unwrap();
    set_age(&notes, 2 * DAY);
    let old_mtime = mtime(&notes);

    std::fs::remove_file(model_dir.join("source.txt")).unwrap();
    symlink(&notes, model_dir.join("source.txt")).unwrap();

    let second = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&second).0, 4, "{second}");
    assert_eq!(second["cache"]["hit"], true, "{second}");
    assert_eq!(
        std::fs::read_to_string(&notes).unwrap(),
        "review fixture notes\n",
        "warm check overwrote outside file through source.txt symlink"
    );
    assert_eq!(
        mtime(&notes),
        old_mtime,
        "warm check touched mtime of outside file through source.txt symlink"
    );
    assert!(
        model_dir.join("source.txt").is_symlink(),
        "symlink at source.txt was unexpectedly replaced"
    );
}

/// Removing `.complete` inside `v1/bundled/<hash>/` and placing a foreign file `notes.txt` must
/// cause a subsequent `warpspec check` to refuse replacing that directory and preserve `notes.txt`
/// untouched
#[test]
fn incomplete_bundled_with_foreign_file_is_refused_and_preserved() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "IncompleteBundled", 4);

    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");

    let bundled_dir = only_file(&v1.join("bundled"));
    std::fs::remove_file(bundled_dir.join(".complete")).unwrap();
    let notes = bundled_dir.join("notes.txt");
    std::fs::write(&notes, "review fixture notes\n").unwrap();

    let second = check_cmd(&tla, &cache).output().unwrap();
    assert_eq!(
        second.status.code(),
        Some(1),
        "expected refusal on incomplete bundled dir with foreign file: {}",
        stdout(&second)
    );
    assert!(
        notes.is_file(),
        "foreign notes.txt inside incomplete bundled/ was deleted"
    );
    assert_eq!(
        std::fs::read_to_string(&notes).unwrap(),
        "review fixture notes\n"
    );
}

/// A `--cpu-backend rustc` check of `tla` on `cache` under the default cap
fn rustc_check(tla: &Path, cache: &Path) -> Value {
    let mut cmd = bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--json",
        "--cache-dir",
    ]);
    cmd.arg(cache).arg(tla);
    json(&run_ok(&mut cmd))
}

/// The managed bytes `cache status` counts in its area `name`
fn area_bytes(status: &Value, name: &str) -> u64 {
    status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == name)
        .map_or(0, |a| a["bytes"].as_u64().unwrap())
}

/// A real cargo build directory is larger than the default 128 MiB cap by itself, and the trim
/// after the build that used it once removed every other compiled runner to make room for it.
/// Checking A, B, A, B with the rustc backend under the default cap now builds A, then B in the
/// same build directory, and reuses both runners after. The build directory is stamped and
/// classified as managed `build`; a later session that does not build there removes it first when
/// it alone exceeds the cap, keeping the runners that fit, and `cache prune --max-bytes 0` removes
/// it
#[test]
fn real_rustc_runners_survive_their_build_directory_and_are_reused_in_turn() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let a = spec(t.path(), "RustcA", 3);
    let b = spec(t.path(), "RustcB", 4);

    let first = rustc_check(&a, &cache);
    assert_eq!(counts(&first).0, 3, "{first}");
    assert_eq!(first["cache"]["hit"], false, "{first}");
    let target_dir = only_file(&v1.join("targets"));
    let hash = target_dir
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let marker = std::fs::read_to_string(target_dir.join(".warpspec-target")).unwrap();
    assert_eq!(marker, format!("warpspec-host-target\n{hash}\n"));
    let model = |out: &Value| PathBuf::from(out["cache"]["dir"].as_str().unwrap());
    let (model_a, stamped) = (model(&first), mtime(&target_dir.join(".warpspec-target")));

    // B compiles in the build directory A left, and A's runner stays
    let second = rustc_check(&b, &cache);
    assert_eq!(counts(&second).0, 4, "{second}");
    assert_eq!(second["cache"]["hit"], false, "{second}");
    let model_b = model(&second);
    assert!(model_a.join("runner").is_file() || model_a.join("runner.exe").is_file());
    assert_eq!(mtime(&target_dir.join(".warpspec-target")), stamped);

    for (tla, n, dir) in [(&a, 3, &model_a), (&b, 4, &model_b), (&a, 3, &model_a)] {
        let again = rustc_check(tla, &cache);
        assert_eq!(counts(&again).0, n, "{again}");
        assert_eq!(
            again["cache"]["hit"], true,
            "rebuilt a cached runner: {again}"
        );
        assert_eq!(again["cache"]["inputs_hit"], true, "{again}");
        assert_eq!(&model(&again), dir, "{again}");
    }

    let st = status_json(&cache, None);
    let areas = st["areas"].as_array().unwrap();
    let build = areas
        .iter()
        .find(|a| a["name"] == "build")
        .unwrap_or_else(|| panic!("rustc target dir not classified as build: {st}"));
    assert_eq!(build["managed"], true, "{st}");
    assert_eq!(build["entries"], 1, "{st}");
    assert!(
        areas.iter().all(|a| a["name"] != "other"),
        "real rustc build produced unexpected other entries: {st}"
    );

    // a JIT check under a cap that holds everything but the build directory removes only it
    let build_bytes = area_bytes(&st, "build");
    let rest = st["managed_bytes"].as_u64().unwrap() - build_bytes;
    let cap = rest + (16 << 20);
    assert!(
        cap < build_bytes,
        "build directory of {build_bytes} bytes fits {cap}: {st}"
    );
    let c = spec(t.path(), "JitC", 5);
    let out = json(&run_ok(
        check_cmd(&c, &cache).args(["--cache-max", &cap.to_string()]),
    ));
    assert_eq!(counts(&out).0, 5, "{out}");
    assert!(!target_dir.exists(), "kept a build directory over the cap");
    assert!(
        model_a.is_dir() && model_b.is_dir(),
        "removed runners that fit"
    );
    for (tla, n) in [(&a, 3), (&b, 4)] {
        let again = rustc_check(tla, &cache);
        assert_eq!(counts(&again).0, n, "{again}");
        assert_eq!(again["cache"]["hit"], true, "{again}");
    }

    let pruned = prune_json(&cache, false);
    assert_eq!(pruned["refused"], Value::Null, "{pruned}");
    assert!(!model_a.exists() && !model_b.exists(), "{pruned}");
}

/// The file under `dir`, at any depth, whose name `pick` accepts
fn find_file(dir: &Path, pick: &dyn Fn(&str) -> bool) -> Option<PathBuf> {
    for entry in std::fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let ft = entry.file_type().unwrap();
        if ft.is_dir() {
            if let Some(found) = find_file(&entry.path(), pick) {
                return Some(found);
            }
        } else if ft.is_file() && entry.file_name().to_str().is_some_and(pick) {
            return Some(entry.path());
        }
    }
    None
}

/// A `--cpu-backend rustc` build cut short (Ctrl-C, a timeout, a killed check) leaves rustc's,
/// LLVM's and the linker's scratch where rustc writes the host library: codegen objects, files
/// written in place of an artifact, and rustc's metadata, linker and archive scratch
/// directories. The next check builds over them with TLC's counts, `cache status` counts the
/// build directory as managed `build`, and `cache clean --all` removes it. A foreign file inside
/// such a scratch directory, or a symlink named like a codegen object, still makes the build
/// directory foreign: the check refuses it and `cache clean --all` keeps it
#[test]
fn an_interrupted_rustc_build_leaves_a_build_directory_the_next_check_reuses() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let a = spec(t.path(), "CutA", 3);
    let b = spec(t.path(), "CutB", 4);
    let first = rustc_check(&a, &cache);
    assert_eq!(counts(&first).0, 3, "{first}");
    let target_dir = only_file(&v1.join("targets"));

    // where rustc wrote the host library: a unit's `out/` under cargo 1.100, `deps/` before
    let rlib = find_file(&target_dir.join("release"), &|n| {
        n.starts_with("libwarpspec_host-") && n.ends_with(".rlib")
    })
    .expect("the build wrote the host library");
    let out = rlib.parent().unwrap().to_path_buf();
    let name = rlib.file_name().unwrap().to_str().unwrap();
    let unit = &name["lib".len()..name.len() - ".rlib".len()];
    let cgu = format!("{unit}.0a1b2c3d4e5f6g7h8i9j0k1l2.1abcdef.rcgu.o");
    let leftovers = [
        cgu.clone(),
        format!("{cgu}.temp-stream-Ab12Cd"),
        format!("{name}.temp-archive-a1b2c3d.a"),
        format!("{unit}.tmp0a1b2c3"),
        format!(".{unit}.123456"),
        "rmetaAb12Cd/full.rmeta".to_owned(),
        "rustcXy34Zw/lib.rmeta".to_owned(),
        "rustcXy34Zw/lib.rmeta-link".to_owned(),
        "rustcXy34Zw/symbols.o".to_owned(),
        ".tmpQw56Er.temp-archive/tmp.a".to_owned(),
    ];
    for rel in &leftovers {
        let path = out.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, b"partial").unwrap();
    }
    std::fs::create_dir_all(out.join("rustcXy34Zw/raw-dylibs")).unwrap();

    let second = rustc_check(&b, &cache);
    assert_eq!(second["result"], "ok", "{second}");
    assert_eq!(counts(&second).0, 4, "{second}");
    assert_eq!(second["cache"]["hit"], false, "{second}");
    let st = status_json(&cache, None);
    let areas = st["areas"].as_array().unwrap();
    let build = areas.iter().find(|a| a["name"] == "build");
    assert_eq!(build.map(|b| &b["entries"]), Some(&Value::from(1)), "{st}");
    assert!(areas.iter().all(|a| a["name"] != "other"), "{st}");

    // a foreign file in rustc's scratch, or a symlink named like its object, is not rustc's
    for (rel, link) in [
        ("rmetaAb12Cd/notes.txt", false),
        ("x.0a1b2c3d.1abcdef.rcgu.o", true),
    ] {
        let path = out.join(rel);
        if !link {
            std::fs::write(&path, "mine").unwrap();
        } else if cfg!(unix) {
            #[cfg(unix)]
            std::os::unix::fs::symlink(t.path().join("CutA.tla"), &path).unwrap();
        } else {
            // a directory is no codegen object either
            std::fs::create_dir(&path).unwrap();
        }
        let mut cmd = bare(&["check", "--cpu", "--cpu-backend", "rustc", "--cache-dir"]);
        let refused = cmd
            .arg(&cache)
            .arg(spec(t.path(), "CutC", 5))
            .output()
            .unwrap();
        let said = format!(
            "{}{}",
            stdout(&refused),
            String::from_utf8_lossy(&refused.stderr)
        );
        assert_eq!(refused.status.code(), Some(1), "{rel}: {said}");
        assert!(
            said.contains("refusing to build into contaminated or symlinked build directory")
                && said.contains("move the directory aside to let warpspec rebuild it"),
            "{rel}: {said}"
        );
        run_ok(bare(&["cache", "clean", "--all", "--json", "--cache-dir"]).arg(&cache));
        assert!(
            std::fs::symlink_metadata(&path).is_ok() && target_dir.is_dir(),
            "{rel}: cache clean removed a foreign build directory"
        );
        std::fs::remove_file(&path)
            .or_else(|_| std::fs::remove_dir(&path))
            .unwrap();
    }

    // with only rustc's own scratch left, `cache clean --all` removes the build directory
    for rel in &leftovers {
        assert!(out.join(rel).is_file(), "{rel} is gone before the clean");
    }
    run_ok(bare(&["cache", "clean", "--all", "--json", "--cache-dir"]).arg(&cache));
    assert!(!target_dir.exists(), "cache clean kept a build directory");
}

/// `cache status`, `--json` of `bare` with `args`, on `cache`
fn cache_json(cache: &Path, args: &[&str]) -> Value {
    let mut cmd = bare(args);
    cmd.args(["--json", "--cache-dir"]).arg(cache);
    json(&run_ok(&mut cmd))
}

/// A directory named like a model under `v1/models/` that warpspec never stamped, or a file in
/// `inputs/`, `digests/`, `code/` or `ptx/` named as warpspec names one but not in its format, is
/// a user's: `cache status` counts none of it as managed, and the trim after `check --cache-max
/// 0`, `cache prune --max-bytes 0` and `cache clean --all` all leave it byte for byte
#[test]
fn unstamped_model_dirs_and_foreign_format_files_are_never_counted_or_deleted() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let foreign: Vec<(PathBuf, &str)> = vec![
        (
            v1.join(format!("models/{}/model.rs", "f".repeat(20))),
            "// manually saved project source\n",
        ),
        (
            v1.join(format!("inputs/{}.json", "e".repeat(64))),
            "my notes, not JSON\n",
        ),
        (
            v1.join(format!("digests/{}", "d".repeat(32))),
            "a digest I wrote down\n",
        ),
        (
            v1.join(format!("code/{}-{}.wscode", "0".repeat(16), "c".repeat(40))),
            "not compiled code\n",
        ),
        (v1.join(format!("ptx/{}.ptx", "b".repeat(20))), "not PTX\n"),
        (
            v1.join(format!("cuda/{}.cubin", "a".repeat(20))),
            "not a cubin\n",
        ),
    ];
    for (path, text) in &foreign {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let intact = |when: &str| {
        for (path, text) in &foreign {
            assert_eq!(
                std::fs::read_to_string(path).ok().as_deref(),
                Some(*text),
                "{when} changed {}",
                path.display()
            );
        }
    };

    let status = cache_json(&cache, &["cache", "status"]);
    assert_eq!(status["managed_bytes"], 0, "{status}");
    assert_eq!(status["models"], 0, "{status}");

    let tla = spec(t.path(), "ForeignModel", 3);
    let out = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&out).0, 3, "{out}");
    intact("check --cache-max 0");

    let pruned = cache_json(&cache, &["cache", "prune", "--max-bytes", "0"]);
    assert!(
        foreign.iter().all(|(path, _)| !lists(&pruned, path)),
        "{pruned}"
    );
    intact("cache prune --max-bytes 0");

    let cleaned = cache_json(&cache, &["cache", "clean", "--all"]);
    assert!(cleaned["removed_count"].as_u64().unwrap() > 0, "{cleaned}");
    intact("cache clean --all");
    let status = cache_json(&cache, &["cache", "status"]);
    assert_eq!(status["managed_bytes"], 0, "{status}");
}

/// The files directly in the layout's area `top` whose names end with `suffix`
fn files_in(v1: &Path, top: &str, suffix: &str) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = std::fs::read_dir(v1.join(top))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.to_string_lossy().ends_with(suffix))
        .collect();
    out.sort();
    out
}

const NOTES: &str = "My own notes\n";

/// A file at the exact name the next check writes in `inputs/`, `code/` or (on Unix, which
/// remembers digests) `digests/`, but not in the format warpspec writes there, is a user's.
/// Maintenance already keeps it as foreign; the writers now hold to the same rule, so the next
/// checks keep it byte for byte, still give the right answer, and `cache status` still counts it
/// as other
#[test]
fn a_foreign_file_at_the_next_write_key_is_never_replaced() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "ForeignKey", 4);
    let out = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&out).0, 4, "{out}");

    let mut planted = files_in(&v1, "inputs", ".json");
    planted.extend(files_in(&v1, "code", ".wscode"));
    #[cfg(unix)]
    planted.extend(files_in(&v1, "digests", ""));
    let expected = if cfg!(unix) { 3 } else { 2 };
    assert_eq!(planted.len(), expected, "{planted:?}");
    for path in &planted {
        std::fs::write(path, NOTES).unwrap();
    }

    for _ in 0..2 {
        let out = json(&run_ok(&mut check_cmd(&tla, &cache)));
        assert_eq!(counts(&out).0, 4, "{out}");
        assert_eq!(
            out["cache"]["inputs_hit"], false,
            "read a foreign record: {out}"
        );
        for path in &planted {
            assert_eq!(
                std::fs::read_to_string(path).unwrap(),
                NOTES,
                "replaced {}",
                path.display()
            );
        }
    }
    let status = status_json(&cache, None);
    let other = status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .unwrap_or_else(|| panic!("{status}"));
    assert_eq!(other["entries"], planted.len(), "{status}");
    assert_eq!(other["bytes"], NOTES.len() * planted.len(), "{status}");
}

/// Like [`a_foreign_file_at_the_next_write_key_is_never_replaced`], for the direct PTX a GPU
/// build writes to `ptx/<key>.ptx`, which needs no GPU. On macOS `--gpu` always means Metal
#[cfg(not(target_os = "macos"))]
#[test]
fn a_foreign_file_at_the_next_ptx_key_is_never_replaced() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "ForeignPtx", 3);
    let build = || {
        let mut cmd = bare(&["check", "--gpu", "--build-only", "--json", "--cache-dir"]);
        cmd.arg(&cache)
            .arg(&tla)
            .env("WARPSPEC_ARCH", "sm_120")
            .env("WARPSPEC_CUDA_BACKEND", "ptx")
            .env_remove("WARPSPEC_NO_GPU");
        json(&run_ok(&mut cmd))
    };
    let first = build();
    assert_eq!(first["result"], "built", "{first}");
    let key = first["cache"]["key"].as_str().unwrap();
    let kernel = v1.join("ptx").join(format!("{key}.ptx"));
    assert!(kernel.is_file(), "{first}");
    std::fs::write(&kernel, NOTES).unwrap();

    for _ in 0..2 {
        let again = build();
        assert_eq!(again["result"], "built", "{again}");
        assert_eq!(std::fs::read_to_string(&kernel).unwrap(), NOTES);
    }
}

/// A model directory warpspec made carries its stamp from the first check, so it is counted and
/// evicted like any managed entry, while a copy of it under another key is not warpspec's
#[test]
fn a_checked_model_dir_is_stamped_and_a_copy_under_another_key_is_foreign() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "StampedModel", 3);
    run_ok(check_cmd(&tla, &cache).args(["--cache-max", "unlimited"]));
    let model = only_file(&v1.join("models"));
    let key = model.file_name().unwrap().to_str().unwrap().to_string();
    assert_eq!(
        std::fs::read_to_string(model.join(".warpspec-model")).unwrap(),
        format!("warpspec-model\n{key}\n")
    );
    let copy = v1.join(format!("models/{}", "9".repeat(20)));
    std::fs::create_dir_all(&copy).unwrap();
    for name in [".warpspec-model", "model.rs"] {
        std::fs::copy(model.join(name), copy.join(name)).unwrap();
    }
    let status = cache_json(&cache, &["cache", "status"]);
    assert_eq!(status["models"], 1, "{status}");
    let cleaned = cache_json(&cache, &["cache", "clean", "--models"]);
    assert!(lists_removed(&cleaned, &model), "{cleaned}");
    assert!(!model.exists());
    assert!(copy.join("model.rs").is_file(), "{cleaned}");
}

/// Whether a `cache clean` report removed `path`
fn lists_removed(clean: &Value, path: &Path) -> bool {
    clean["removed"]
        .as_array()
        .unwrap()
        .iter()
        .any(|r| r["path"] == path.to_str().unwrap())
}

/// A user's file in a directory named like warpspec's scratch (`v1/tmp/`), spill (`v1/spill/`) or
/// NVRTC install (`nvrtc/`) entry is never deleted by `cache clean --all`, while the scratch
/// directory warpspec stamped, the spill files a killed search left and a whole NVRTC install are
#[test]
fn clean_all_keeps_foreign_files_in_scratch_spill_and_nvrtc_entries() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let notes = [
        v1.join("tmp/gen-1-2-3/notes.txt"),
        v1.join("spill/warpspec-spill-1-2/notes.txt"),
        cache.join("nvrtc/13.0-linux-x86_64/notes.txt"),
    ];
    for path in &notes {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, "manually saved notes\n").unwrap();
    }
    // what warpspec leaves: a stamped scratch directory, the spill files of a killed search,
    // and a whole NVRTC install with its SONAME link
    let scratch = write_aged(&v1, "tmp/gen-4-5-6/model.rs", 64, DAY);
    let spill = write_aged(&v1, "spill/warpspec-spill-7-8-9/0.bin", 64, DAY);
    let live = write_aged(&v1, "spill/warpspec-spill-7-8/live-3.bin", 64, DAY);
    let install = cache.join("nvrtc/13.0.48-linux-x86_64");
    write_aged(&cache, "nvrtc/13.0.48-linux-x86_64/LICENSE", 16, DAY);
    write_aged(
        &cache,
        "nvrtc/13.0.48-linux-x86_64/lib/libnvrtc.so.13",
        64,
        DAY,
    );
    #[cfg(unix)]
    std::os::unix::fs::symlink("libnvrtc.so.13", install.join("lib/libnvrtc.so")).unwrap();
    stamp_nvrtc(&install);

    let cleaned = cache_json(&cache, &["cache", "clean", "--all"]);
    for path in &notes {
        assert_eq!(
            std::fs::read_to_string(path).ok().as_deref(),
            Some("manually saved notes\n"),
            "clean --all removed {}: {cleaned}",
            path.display()
        );
    }
    for gone in [&scratch, &spill, &live, &install] {
        assert!(!gone.exists(), "{} survived: {cleaned}", gone.display());
    }
}

/// A module planted in the finished `v1/bundled/<hash>/gen/modules/`, as a symlink to one outside
/// the cache or as a file, is never handed to the generator: the check refuses the tree, leaves
/// what is there, and never checks a spec against the planted module
#[test]
fn a_module_planted_in_a_ready_bundled_tree_is_never_loaded() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "Seed", 3);
    run_ok(&mut check_cmd(&tla, &cache));
    let modules = only_file(&v1.join("bundled")).join("gen/modules");

    let outside = t.path().join("outside/OutsideReview.tla");
    std::fs::create_dir_all(outside.parent().unwrap()).unwrap();
    let module = "---- MODULE OutsideReview ----\nN == 1\n====\n";
    std::fs::write(&outside, module).unwrap();
    let probe_dir = t.path().join("other-spec");
    std::fs::create_dir_all(&probe_dir).unwrap();
    let probe = probe_dir.join("UsesOutside.tla");
    std::fs::write(
        &probe,
        "---- MODULE UsesOutside ----\nEXTENDS OutsideReview\nVARIABLE x\nInit == x = 0\nNext == x' = N\nOk == x # N\n====\n",
    )
    .unwrap();
    std::fs::write(
        probe_dir.join("UsesOutside.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Ok\n",
    )
    .unwrap();

    // a cache with no planted module stops: the module is nowhere a check looks
    let fresh = check_cmd(&probe, &t.path().join("fresh")).output().unwrap();
    assert_eq!(json(&fresh)["result"], "stopped", "{}", stdout(&fresh));

    let planted = modules.join("OutsideReview.tla");
    #[cfg(unix)]
    let ways: Vec<&str> = vec!["symlink", "file"];
    #[cfg(not(unix))]
    let ways: Vec<&str> = vec!["file"];
    for way in ways {
        match way {
            #[cfg(unix)]
            "symlink" => std::os::unix::fs::symlink(&outside, &planted).unwrap(),
            _ => std::fs::write(&planted, module).unwrap(),
        }
        let o = check_cmd(&probe, &cache).output().unwrap();
        assert_ne!(o.status.code(), Some(12), "{way}: {}", stdout(&o));
        assert_eq!(o.status.code(), Some(1), "{way}: {}", stdout(&o));
        let v = json(&o);
        assert_ne!(v["result"], "violation", "{way}: {v}");
        assert!(
            std::fs::symlink_metadata(&planted).is_ok(),
            "{way}: the planted module was deleted"
        );
        assert_eq!(std::fs::read_to_string(&outside).unwrap(), module);
        std::fs::remove_file(&planted).unwrap();
    }
    // with the plant gone the tree is warpspec's again, and checks use it
    let again = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&again).0, 3, "{again}");
}

/// A pre-existing unstamped `v1/models/<hex>/` directory holding a user's `model.rs` must never be
/// adopted or stamped with `.warpspec-model` by `warpspec check`, so neither `check` nor `cache
/// clean --models` can mutate or delete the user's file
#[test]
fn unstamped_model_dir_is_refused_and_user_source_preserved() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let tla = spec(t.path(), "ClaimGuard", 4);

    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");
    let model = PathBuf::from(first["cache"]["dir"].as_str().unwrap());

    cache_json(&cache, &["cache", "clean", "--models"]);
    assert!(!model.exists());

    std::fs::create_dir_all(&model).unwrap();
    let foreign = model.join("model.rs");
    std::fs::write(&foreign, "// My own Rust source file\n").unwrap();

    let before = cache_json(&cache, &["cache", "status"]);
    assert!(
        !before["areas"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a["name"] == "models"),
        "{before}"
    );

    let second = check_cmd(&tla, &cache).output().unwrap();
    assert_eq!(
        second.status.code(),
        Some(1),
        "check must refuse an unstamped model directory: {}",
        stdout(&second)
    );
    assert!(
        !model.join(".warpspec-model").exists(),
        "check stamped .warpspec-model into a pre-existing unstamped directory"
    );
    assert_eq!(
        std::fs::read_to_string(&foreign).unwrap(),
        "// My own Rust source file\n"
    );

    let after = cache_json(&cache, &["cache", "status"]);
    assert_eq!(after["models"], 0, "{after}");
    assert!(
        after["areas"].as_array().unwrap().iter().any(|a| {
            a["name"] == "other" && a["dirs"].as_array().unwrap().iter().any(|d| d == "models")
        }),
        "{after}"
    );
    assert!(
        !after["areas"].as_array().unwrap().iter().any(|a| {
            a["name"] == "models" && a["dirs"].as_array().unwrap().iter().any(|d| d == "models")
        }),
        "{after}"
    );

    let clean = cache_json(&cache, &["cache", "clean", "--models"]);
    assert!(!lists_removed(&clean, &model), "{clean}");
    assert_eq!(
        std::fs::read_to_string(&foreign).unwrap(),
        "// My own Rust source file\n"
    );
}

/// A symlink at `v1/spill` pointing outside the cache must never be followed by `warpspec check` or
/// orphan spill cleanup, and an exterior `warpspec-spill-<pid>-*` folder holding user data must
/// stay untouched
#[cfg(unix)]
#[test]
fn symlinked_v1_spill_never_deletes_external_folder_with_user_data() {
    use std::os::unix::fs::symlink;

    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let outside = t.path().join("other-project");
    std::fs::create_dir_all(&outside).unwrap();
    let v1 = layout(&cache);
    std::fs::create_dir_all(&v1).unwrap();
    symlink(&outside, v1.join("spill")).unwrap();

    let tla = spec(t.path(), "SpillLink", 5);
    // create `outside/warpspec-spill-<pid>-123/notes.txt` with the exact PID that `exec` hands
    // to `warpspec check`, matching the repro
    let script = r#"d="$1/warpspec-spill-$$-123"; mkdir "$d"; printf keep > "$d/notes.txt"; shift; exec "$@""#;
    let mut cmd = Command::new("bash");
    cmd.args(["-ec", script, "repro"])
        .arg(&outside)
        .arg(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "check",
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--json",
            "--quiet",
            "--cache-dir",
        ])
        .arg(&cache)
        .arg(&tla)
        .env("WARPSPEC_NO_GPU", "1")
        .env_remove("WARPSPEC_CACHE_DIR")
        .env_remove("WARPSPEC_CACHE_MAX")
        .env_remove("WARPSPEC_CODE_CACHE_MAX")
        .env_remove("WARPSPEC_ISOLATE_RUNNER")
        .env_remove("WARPSPEC_CPU_BACKEND");

    let out = json(&run_ok(&mut cmd));
    assert_eq!(counts(&out).0, 5, "{out}");
    assert!(v1.join("spill").is_symlink());
    let kept: Vec<_> = std::fs::read_dir(&outside)
        .unwrap()
        .flatten()
        .map(|e| e.path().join("notes.txt"))
        .filter(|p| p.is_file())
        .collect();
    assert_eq!(kept.len(), 1, "external notes.txt was deleted: {kept:?}");
    assert_eq!(std::fs::read_to_string(&kept[0]).unwrap(), "keep");
}

/// Editing a bundled module in place under `v1/bundled/<hash>/gen/modules/` must cause `warpspec
/// check` to refuse the tampered tree and preserve the user's edited file untouched (and `cache
/// clean` must keep it as `other`)
#[test]
fn edited_bundled_module_is_refused_and_preserved_untouched() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "BundledEdit", 4);

    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");

    let bags = only_file(&v1.join("bundled")).join("gen/modules/Bags.tla");
    let original = std::fs::read_to_string(&bags).unwrap();
    let edited = format!("{original}\\* My own appended comment\n");
    std::fs::write(&bags, &edited).unwrap();

    let second = check_cmd(&tla, &cache).output().unwrap();
    assert_eq!(
        second.status.code(),
        Some(1),
        "check must refuse an edited bundled module: {}",
        stdout(&second)
    );
    assert_eq!(
        std::fs::read_to_string(&bags).unwrap(),
        edited,
        "check overwrote the user's edited Bags.tla"
    );

    let clean = cache_json(&cache, &["cache", "clean", "--all"]);
    assert_eq!(
        std::fs::read_to_string(&bags).unwrap(),
        edited,
        "cache clean --all deleted an edited bundled module: {clean}"
    );
}

/// A warm input + code hit must not replace `v1/models/<hex>/source.txt` or advance its mtime
/// within the 1-hour touch throttle, while a stale (>1h) `source.txt` is refreshed in place
/// without changing its inode
#[test]
fn warm_hit_keeps_source_txt_inode_and_respects_hourly_touch_throttle() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let tla = spec(t.path(), "WarmMtime", 4);

    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");
    let source = PathBuf::from(first["cache"]["dir"].as_str().unwrap()).join("source.txt");
    let before_meta = std::fs::metadata(&source).unwrap();
    let before_mtime = before_meta.modified().unwrap();
    #[cfg(unix)]
    let before_ino = std::os::unix::fs::MetadataExt::ino(&before_meta);

    let second = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(second["cache"]["hit"], true, "{second}");
    assert_eq!(second["cache"]["inputs_hit"], true, "{second}");
    let after_meta = std::fs::metadata(&source).unwrap();
    assert_eq!(
        after_meta.modified().unwrap(),
        before_mtime,
        "warm hit advanced source.txt mtime within one hour"
    );
    #[cfg(unix)]
    assert_eq!(
        std::os::unix::fs::MetadataExt::ino(&after_meta),
        before_ino,
        "warm hit replaced source.txt inode"
    );

    // once older than 1 hour, a warm hit refreshes mtime in place (same inode)
    set_age(&source, 2 * HOUR);
    let stale_mtime = mtime(&source);
    let third = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(third["cache"]["hit"], true, "{third}");
    assert_eq!(third["cache"]["inputs_hit"], true, "{third}");
    let refreshed_meta = std::fs::metadata(&source).unwrap();
    assert!(
        refreshed_meta.modified().unwrap() > stale_mtime,
        "warm hit did not refresh stale source.txt mtime"
    );
    #[cfg(unix)]
    assert_eq!(
        std::os::unix::fs::MetadataExt::ino(&refreshed_meta),
        before_ino,
        "stale warm hit replaced source.txt inode instead of touching in place"
    );

    // a warm hit leaves a `source.txt` that no longer names this spec as it is, rather than
    // writing it again
    std::fs::write(&source, "Local source notes\n").unwrap();
    let fourth = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(fourth["cache"]["inputs_hit"], true, "{fourth}");
    assert_eq!(
        std::fs::read_to_string(&source).unwrap(),
        "Local source notes\n"
    );
}

/// A foreign JSON object at the exact `v1/inputs/<hash>.json` key (and foreign partial JSON,
/// foreign un-headed digest, foreign valid PTX, foreign raw ELF cubin) is never overwritten by
/// `check`, never counted as managed by `cache status`, and never deleted by `cache prune
/// --max-bytes 0`, `cache clean --all`, or `check --cache-max 0` auto-eviction
#[test]
fn foreign_json_and_unheaded_files_across_areas_survive_check_prune_clean_and_eviction() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "ForeignJson", 4);

    // 1. Populate v1/inputs/<hash>.json (and digests/ on Unix, code/ everywhere)
    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&first).0, 4, "{first}");
    let input_file = only_file(&v1.join("inputs"));
    #[cfg(unix)]
    let exact_digest = {
        let f = only_file(&v1.join("digests"));
        let stem = f.file_name().unwrap().to_str().unwrap().to_string();
        if stem != "b".repeat(32) {
            let text = format!("{stem}{}\n{}\n", "0".repeat(32), "1".repeat(64));
            std::fs::write(&f, &text).unwrap();
            Some((f, text))
        } else {
            None
        }
    };

    // 2. Replace v1/inputs/<hash>.json with unrelated valid JSON, plus plant lookalike foreign
    //    files in every other file-entry area (partial JSON, two-hash digest without header,
    //    valid PTX without warpspec header, raw ELF cubin without WSCUBIN1 magic)
    let foreign_json = "{\"owner\":\"foreign tool\",\"work\":\"keep this record\"}\n";
    let foreign_partial_json = v1.join(format!("inputs/{}.json.partial-99", "a".repeat(64)));
    let foreign_digest = v1.join(format!("digests/{}", "b".repeat(32)));
    let foreign_digest_text = format!("{}\n{}\n", "b".repeat(64), "c".repeat(64));
    let foreign_ptx = v1.join(format!("ptx/{}.ptx", "d".repeat(20)));
    let foreign_ptx_text = ".version 8.0\n.target sm_89\n// foreign PTX\n";
    let foreign_cubin = v1.join(format!("cuda/{}.cubin", "e".repeat(20)));
    let foreign_cubin_bytes: Vec<u8> = b"\x7fELF\x02\x01\x01\x00foreign-cubin".to_vec();

    std::fs::write(&input_file, foreign_json).unwrap();
    std::fs::write(&foreign_partial_json, foreign_json).unwrap();
    std::fs::create_dir_all(foreign_digest.parent().unwrap()).unwrap();
    std::fs::write(&foreign_digest, &foreign_digest_text).unwrap();
    std::fs::create_dir_all(foreign_ptx.parent().unwrap()).unwrap();
    std::fs::write(&foreign_ptx, foreign_ptx_text).unwrap();
    std::fs::create_dir_all(foreign_cubin.parent().unwrap()).unwrap();
    std::fs::write(&foreign_cubin, &foreign_cubin_bytes).unwrap();

    let assert_all_intact = |when: &str| {
        assert_eq!(
            std::fs::read_to_string(&input_file).unwrap(),
            foreign_json,
            "{when} altered foreign JSON at inputs key"
        );
        assert_eq!(
            std::fs::read_to_string(&foreign_partial_json).unwrap(),
            foreign_json,
            "{when} altered foreign partial JSON"
        );
        assert_eq!(
            std::fs::read_to_string(&foreign_digest).unwrap(),
            foreign_digest_text,
            "{when} altered foreign unheaded digest"
        );
        assert_eq!(
            std::fs::read_to_string(&foreign_ptx).unwrap(),
            foreign_ptx_text,
            "{when} altered foreign unheaded PTX"
        );
        assert_eq!(
            std::fs::read(&foreign_cubin).unwrap(),
            foreign_cubin_bytes,
            "{when} altered foreign raw ELF cubin"
        );
        #[cfg(unix)]
        if let Some((f, text)) = &exact_digest {
            assert_eq!(
                std::fs::read_to_string(f).unwrap(),
                *text,
                "{when} altered foreign unheaded digest at exact key"
            );
        }
    };

    // 3. Re-running `check` must treat foreign JSON as a miss and refuse to overwrite it
    let second = json(&run_ok(&mut check_cmd(&tla, &cache)));
    assert_eq!(counts(&second).0, 4, "{second}");
    assert_eq!(second["cache"]["inputs_hit"], false, "{second}");
    assert_all_intact("second check");

    // 4. `cache status` must classify all foreign files under `other`, never managed
    let status = status_json(&cache, None);
    let other_entries = status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .and_then(|a| a["entries"].as_u64())
        .unwrap_or(0);
    #[cfg(unix)]
    let expected_foreign = 5 + u64::from(exact_digest.is_some());
    #[cfg(not(unix))]
    let expected_foreign = 5u64;
    assert_eq!(other_entries, expected_foreign, "{status}");

    // 5. `cache prune --max-bytes 0` must NOT delete any foreign file
    let pruned = cache_json(&cache, &["cache", "prune", "--max-bytes", "0"]);
    assert!(!lists(&pruned, &input_file), "{pruned}");
    assert!(!lists(&pruned, &foreign_partial_json), "{pruned}");
    assert!(!lists(&pruned, &foreign_digest), "{pruned}");
    assert!(!lists(&pruned, &foreign_ptx), "{pruned}");
    assert!(!lists(&pruned, &foreign_cubin), "{pruned}");
    assert_all_intact("cache prune --max-bytes 0");

    // 6. Auto-eviction (`check --cache-max 0`) must NOT delete or overwrite any foreign file
    let evicted = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&evicted).0, 4, "{evicted}");
    assert_eq!(evicted["cache"]["inputs_hit"], false, "{evicted}");
    assert_all_intact("check --cache-max 0");

    // 7. `cache clean --all` must NOT delete any foreign file
    let cleaned = cache_json(&cache, &["cache", "clean", "--all"]);
    assert!(!lists(&cleaned, &input_file), "{cleaned}");
    assert_all_intact("cache clean --all");
    let final_status = status_json(&cache, None);
    assert_eq!(final_status["managed_bytes"], 0, "{final_status}");
}

/// Adding an unexpected user file (such as `host/src/experiment.rs`) or editing an embedded file
/// in place inside an active or stale `v1/runtime/<hash>/` or `v1/bundled/<hash>/` (or
/// `v1/models/<key>/gpu-src/` or `v1/targets/<hash>/`) makes `doctor`, `cache status`, `cache
/// prune`, `cache clean`, and auto-eviction agree: the tree is refused as foreign (`other`) and
/// never deleted
#[test]
fn unexpected_user_files_in_runtime_bundled_models_and_targets_survive_clean_prune_and_eviction() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "RuntimeClean", 4);

    // 1. Populate genuine v1/runtime/<active_hash>/, v1/bundled/<active_hash>/,
    //    v1/targets/<active_hash>/, and v1/models/<key>/ via a rustc check
    let built = rustc_check(&tla, &cache);
    assert_eq!(counts(&built).0, 4, "{built}");
    let active_runtime = only_file(&v1.join("runtime"));
    let active_bundled = only_file(&v1.join("bundled"));
    let active_target = only_file(&v1.join("targets"));
    let active_model = only_file(&v1.join("models"));

    // 2. Plant unexpected user-authored files inside every managed tree kind:
    //    - active runtime/host/src/experiment.rs (exact repro-runtime-clean.sh)
    //    - active bundled/gen/modules/Experiment.tla
    //    - stale runtime/<old_hash>/host/src/experiment.rs (with valid warpspec-tree-v1 manifest)
    //    - stale bundled/<old_hash>/gen/modules/Experiment.tla (with valid manifest)
    //    - stale runtime/<old_hash_2>/ with same-length in-place edit to host/Cargo.toml
    //    - models/<key>/gpu-src/host/src/experiment.rs
    //    - targets/<active_hash>/experiment.rs
    let rt_exp = active_runtime.join("host/src/experiment.rs");
    let rt_exp_text = "// user-authored experiment\npub fn keep_this() {}\n";
    std::fs::write(&rt_exp, rt_exp_text).unwrap();

    let bundled_exp = active_bundled.join("gen/modules/Experiment.tla");
    let bundled_exp_text = "---- MODULE Experiment ----\n====\n";
    std::fs::write(&bundled_exp, bundled_exp_text).unwrap();

    let stale_rt_hash = "0000000000000001";
    plant_runtime(&v1, stale_rt_hash, 64, 10 * DAY);
    let stale_rt_exp = v1.join(format!("runtime/{stale_rt_hash}/host/src/experiment.rs"));
    std::fs::create_dir_all(stale_rt_exp.parent().unwrap()).unwrap();
    std::fs::write(&stale_rt_exp, "pub fn keep_stale_runtime() {}\n").unwrap();

    let stale_rt_edited_hash = "0000000000000002";
    let stale_rt_cargo = plant_runtime(&v1, stale_rt_edited_hash, 64, 10 * DAY);
    let mut edited_cargo = std::fs::read(&stale_rt_cargo).unwrap();
    edited_cargo[0] ^= 0x01;
    std::fs::write(&stale_rt_cargo, &edited_cargo).unwrap();

    let stale_bundled_hash = "0000000000000003";
    plant_bundled(&v1, stale_bundled_hash, 64, 10 * DAY);
    let stale_bundled_exp = v1.join(format!(
        "bundled/{stale_bundled_hash}/gen/modules/Experiment.tla"
    ));
    std::fs::write(&stale_bundled_exp, "---- MODULE StaleExp ----\n====\n").unwrap();

    let gpu_src_exp = active_model.join("gpu-src/host/src/experiment.rs");
    std::fs::create_dir_all(gpu_src_exp.parent().unwrap()).unwrap();
    std::fs::write(&gpu_src_exp, "pub fn keep_gpu_src() {}\n").unwrap();

    let target_exp = active_target.join("experiment.rs");
    std::fs::write(&target_exp, "pub fn keep_target() {}\n").unwrap();

    // 3. `doctor` must fail naming both refused embedded trees (bundled and runtime)
    let doc_out = bare(&["doctor", "--json", "--cache-dir"])
        .arg(&cache)
        .output()
        .unwrap();
    assert_eq!(doc_out.status.code(), Some(1), "{}", stdout(&doc_out));
    let doc = json(&doc_out);
    assert_eq!(doc["ok"], false, "{doc}");
    assert_eq!(doc["cache"]["ok"], false, "{doc}");
    let doc_err = doc["cache"]["error"].as_str().unwrap_or_default();
    assert!(doc_err.contains("experiment.rs"), "{doc}");
    assert!(doc_err.contains("Experiment.tla"), "{doc}");

    // 4. `cache status` must NOT report any of these trees as managed (`runtime`, `models`,
    //    `build` must not include them)
    let status = status_json(&cache, None);
    let area_by_name = |name: &str| {
        status["areas"]
            .as_array()
            .unwrap()
            .iter()
            .find(|a| a["name"] == name)
            .cloned()
    };
    assert!(
        area_by_name("runtime").is_none(),
        "contaminated runtime/bundled trees were still classified as runtime: {status}"
    );
    assert!(
        area_by_name("build").is_none(),
        "contaminated target dir was still classified as build: {status}"
    );
    let other = area_by_name("other").expect("contaminated trees must be in other");
    assert_eq!(other["managed"], false, "{status}");
    assert!(
        other["entries"].as_u64().unwrap() >= 7,
        "expected all 7 contaminated trees in other: {status}"
    );

    let assert_all_preserved = |when: &str| {
        assert_eq!(
            std::fs::read_to_string(&rt_exp).unwrap(),
            rt_exp_text,
            "{when} deleted active runtime experiment.rs"
        );
        assert_eq!(
            std::fs::read_to_string(&bundled_exp).unwrap(),
            bundled_exp_text,
            "{when} deleted active bundled Experiment.tla"
        );
        assert!(
            stale_rt_exp.is_file(),
            "{when} deleted stale runtime experiment.rs"
        );
        assert_eq!(
            std::fs::read(&stale_rt_cargo).unwrap(),
            edited_cargo,
            "{when} deleted stale runtime edited Cargo.toml"
        );
        assert!(
            stale_bundled_exp.is_file(),
            "{when} deleted stale bundled Experiment.tla"
        );
        assert!(
            gpu_src_exp.is_file(),
            "{when} deleted models/<key>/gpu-src/host/src/experiment.rs"
        );
        assert!(
            target_exp.is_file(),
            "{when} deleted targets/<hash>/experiment.rs"
        );
    };

    // 5. `cache prune --max-bytes 0` must preserve EVERY contaminated tree untouched
    let pruned = cache_json(&cache, &["cache", "prune", "--max-bytes", "0"]);
    assert!(!lists(&pruned, &active_runtime), "{pruned}");
    assert!(!lists(&pruned, &active_bundled), "{pruned}");
    assert!(!lists(&pruned, &active_target), "{pruned}");
    assert!(!lists(&pruned, &active_model), "{pruned}");
    assert_all_preserved("cache prune --max-bytes 0");

    // 6. `cache clean` AND `cache clean --all` must preserve EVERY contaminated tree untouched
    let cleaned = cache_json(&cache, &["cache", "clean"]);
    assert!(!lists(&cleaned, &active_runtime), "{cleaned}");
    assert!(!lists(&cleaned, &active_bundled), "{cleaned}");
    assert!(!lists(&cleaned, &active_target), "{cleaned}");
    assert!(!lists(&cleaned, &active_model), "{cleaned}");
    assert_all_preserved("cache clean");

    let cleaned_all = cache_json(&cache, &["cache", "clean", "--all"]);
    assert!(!lists(&cleaned_all, &active_runtime), "{cleaned_all}");
    assert_all_preserved("cache clean --all");

    // 7. Restore bundled/ so `check --cache-max 0` can run and trigger auto-eviction:
    //    auto-eviction must STILL preserve the contaminated active & stale runtime/target/model trees
    std::fs::remove_file(&bundled_exp).unwrap();
    let evicted = json(&run_ok(check_cmd(&tla, &cache).args(["--cache-max", "0"])));
    assert_eq!(counts(&evicted).0, 4, "{evicted}");
    assert_eq!(std::fs::read_to_string(&rt_exp).unwrap(), rt_exp_text);
    assert!(stale_rt_exp.is_file());
    assert_eq!(std::fs::read(&stale_rt_cargo).unwrap(), edited_cargo);
    assert!(stale_bundled_exp.is_file());
    assert!(gpu_src_exp.is_file());
    assert!(target_exp.is_file());
}

/// Starts `WORKERS` copies of `cmd` together and returns their outputs
fn race(cmd: impl Fn() -> Command, workers: usize) -> Vec<Output> {
    use std::sync::{Arc, Barrier};
    let barrier = Arc::new(Barrier::new(workers));
    let runs: Vec<_> = (0..workers)
        .map(|_| {
            let mut cmd = cmd();
            let barrier = Arc::clone(&barrier);
            std::thread::spawn(move || {
                barrier.wait();
                cmd.output().expect("run warpspec")
            })
        })
        .collect();
    runs.into_iter().map(|r| r.join().unwrap()).collect()
}

/// Checks building the same new spec at once all race to create its `v1/models/<key>/`, and none
/// takes another's directory for a foreign one because it saw the directory before the stamp it
/// carries; a directory a user made at that key is still refused by every one of them and left as
/// it was
#[test]
fn concurrent_checks_creating_one_new_model_never_refuse_each_other() {
    const WORKERS: usize = 6;
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let build = |tla: &Path| {
        let mut cmd = check_cmd(tla, &cache);
        cmd.args(["--build-only", "--cache-max", "unlimited", "--threads", "1"]);
        cmd
    };
    let mut failed = Vec::new();
    for trial in 0..8 {
        // a new spec each round, so every worker creates a model key no check made before
        let tla = spec(t.path(), "Race", 100 + trial);
        for o in race(|| build(&tla), WORKERS) {
            if !o.status.success() {
                failed.push(format!("round {trial}: {}", stdout(&o)));
            }
        }
    }
    assert_eq!(failed, Vec::<String>::new());
    let models: Vec<PathBuf> = std::fs::read_dir(layout(&cache).join("models"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(models.len(), 8, "{models:?}");
    for model in &models {
        assert!(
            model.join(".warpspec-model").is_file(),
            "{}",
            model.display()
        );
    }

    // a user's directory at the next spec's key
    let tla = spec(t.path(), "Race", 99);
    let first = json(&run_ok(&mut build(&tla)));
    let model = PathBuf::from(first["cache"]["dir"].as_str().unwrap());
    std::fs::remove_dir_all(&model).unwrap();
    std::fs::create_dir(&model).unwrap();
    std::fs::write(model.join("notes.txt"), "mine\n").unwrap();
    for o in race(|| build(&tla), WORKERS) {
        assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
        assert!(
            stdout(&o).contains("missing warpspec model marker"),
            "{}",
            stdout(&o)
        );
    }
    let names: Vec<_> = std::fs::read_dir(&model)
        .unwrap()
        .map(|e| e.unwrap().file_name())
        .collect();
    assert_eq!(names, ["notes.txt"]);
    assert_eq!(
        std::fs::read_to_string(model.join("notes.txt")).unwrap(),
        "mine\n"
    );
}

/// Only an NVRTC install whose `.warpspec-nvrtc` manifest names it and lists exactly what it
/// holds, or a staging directory an install stamped, is warpspec's under `nvrtc/`. A foreign
/// directory named like an install, an install with no manifest, one with a file added, edited or
/// relinked since its manifest, one carrying another install's manifest and an unstamped staging
/// directory are all `other`: `cache status` counts none of them as NVRTC, and `cache clean
/// --nvrtc`, `cache clean --all` and `cache prune --max-bytes 0` leave them byte for byte
#[test]
fn only_nvrtc_installs_with_their_manifest_are_cleaned() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let nvrtc = cache.join("nvrtc");
    let plant = |name: &str, license: &str| -> PathBuf {
        let install = nvrtc.join(name);
        std::fs::create_dir_all(install.join("lib")).unwrap();
        std::fs::write(install.join("LICENSE"), license).unwrap();
        std::fs::write(install.join("lib/libnvrtc.so.13"), vec![7u8; 4096]).unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("libnvrtc.so.13", install.join("lib/libnvrtc.so")).unwrap();
        install
    };
    let snapshot = |dir: &Path| -> Vec<(PathBuf, Vec<u8>)> {
        let mut out = Vec::new();
        let mut stack = vec![dir.to_path_buf()];
        while let Some(d) = stack.pop() {
            for e in std::fs::read_dir(&d).unwrap() {
                let e = e.unwrap();
                let ft = e.file_type().unwrap();
                if ft.is_dir() {
                    stack.push(e.path());
                } else if ft.is_symlink() {
                    let to = std::fs::read_link(e.path()).unwrap();
                    out.push((e.path(), to.to_string_lossy().into_owned().into_bytes()));
                } else {
                    out.push((e.path(), std::fs::read(e.path()).unwrap()));
                }
            }
        }
        out.sort();
        out
    };

    // the repro: a user's 33-byte directory named like CUDA 13's install
    let repro = nvrtc.join("13.0.48-linux-x86_64");
    std::fs::create_dir_all(&repro).unwrap();
    std::fs::write(repro.join("LICENSE"), "my own notes about this machine\n\n").unwrap();
    // shaped like an install, but from a release that wrote no manifest
    let unstamped = plant("12.9.86-linux-x86_64", "NVIDIA\n");
    // stamped, then a library added beside the listed ones
    let added = plant("13.5.37-linux-x86_64", "NVIDIA\n");
    stamp_nvrtc(&added);
    std::fs::write(added.join("lib/libnvrtc-builtins.so.13"), "extra").unwrap();
    // stamped, then its license edited in place to the same length
    let edited = plant("13.4.1-linux-x86_64", "NVIDIA\n");
    stamp_nvrtc(&edited);
    std::fs::write(edited.join("LICENSE"), "nvidia\n").unwrap();
    // another install's manifest copied in
    let copied = plant("13.3.2-linux-x86_64", "NVIDIA\n");
    std::fs::copy(
        nvrtc.join("13.5.37-linux-x86_64/.warpspec-nvrtc"),
        copied.join(".warpspec-nvrtc"),
    )
    .unwrap();
    // an unstamped staging directory
    let staging = nvrtc.join(".13.0.48-1234-5678");
    std::fs::create_dir_all(&staging).unwrap();
    std::fs::write(staging.join("nvrtc.tar.xz"), "my archive").unwrap();
    // stamped, then relinked to another sibling library, which only Unix links can plant
    #[cfg(unix)]
    let relinked = Some({
        let install = plant("13.2.9-linux-x86_64", "NVIDIA\n");
        std::fs::write(install.join("lib/libnvrtc.so.12"), "old").unwrap();
        stamp_nvrtc(&install);
        std::fs::remove_file(install.join("lib/libnvrtc.so")).unwrap();
        std::os::unix::fs::symlink("libnvrtc.so.12", install.join("lib/libnvrtc.so")).unwrap();
        install
    });
    #[cfg(not(unix))]
    let relinked: Option<PathBuf> = None;
    let foreign: Vec<_> = [&repro, &unstamped, &added, &edited, &copied, &staging]
        .into_iter()
        .chain(relinked.as_ref())
        .collect();
    let kept: Vec<_> = foreign.iter().map(|d| snapshot(d)).collect();

    // what warpspec leaves: a stamped install and the stamped staging directory of an install
    // that was killed
    let ours = plant("12.8.93-linux-x86_64", "NVIDIA\n");
    stamp_nvrtc(&ours);
    let ours_staging = nvrtc.join(".12.8.93-4321-8765");
    std::fs::create_dir_all(ours_staging.join("unpacked/top/lib")).unwrap();
    std::fs::write(
        ours_staging.join(".warpspec-nvrtc-staging"),
        "warpspec-nvrtc-staging\n.12.8.93-4321-8765\n",
    )
    .unwrap();
    std::fs::write(ours_staging.join("nvrtc.tar.xz"), "archive").unwrap();
    std::fs::write(ours_staging.join("unpacked/top/lib/libnvrtc.so.12"), "lib").unwrap();

    let assert_kept = |when: &str| {
        for (dir, before) in foreign.iter().zip(&kept) {
            assert_eq!(&snapshot(dir), before, "{when} changed {}", dir.display());
        }
    };
    let status = status_json(&cache, None);
    let nvrtc_area = status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "nvrtc")
        .unwrap_or_else(|| panic!("{status}"));
    assert_eq!(nvrtc_area["entries"], 2, "{status}");
    let other = status["areas"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "other")
        .unwrap_or_else(|| panic!("{status}"));
    assert_eq!(other["entries"], foreign.len() as u64, "{status}");

    let pruned = cache_json(&cache, &["cache", "prune", "--max-bytes", "0"]);
    assert_eq!(pruned["removed_count"], 0, "{pruned}");
    assert!(ours.exists() && ours_staging.exists(), "{pruned}");
    assert_kept("cache prune --max-bytes 0");

    let cleaned = cache_json(&cache, &["cache", "clean", "--nvrtc"]);
    assert_eq!(cleaned["removed_count"], 2, "{cleaned}");
    assert!(!ours.exists() && !ours_staging.exists(), "{cleaned}");
    assert_kept("cache clean --nvrtc");

    let ours = plant("12.8.93-linux-x86_64", "NVIDIA\n");
    stamp_nvrtc(&ours);
    let cleaned = cache_json(&cache, &["cache", "clean", "--all"]);
    assert!(!ours.exists(), "{cleaned}");
    assert_kept("cache clean --all");
}

/// `cache prune` removes the `.partial-*` files dead writers left in `digests/`, `inputs/`,
/// `code/` and `ptx/` whatever its limit, as the trim after a check does, while keeping a foreign
/// file named like one and every entry that fits the limit
#[test]
fn prune_below_its_limit_still_sweeps_partial_files_dead_writers_left() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let tla = spec(t.path(), "Partials", 4);
    let first = json(&run_ok(&mut check_cmd(&tla, &cache)));
    let model = PathBuf::from(first["cache"]["dir"].as_str().unwrap());
    let partials = [
        write_aged(
            &v1,
            &format!("digests/{}.partial-1234", "e".repeat(32)),
            0,
            HOUR,
        ),
        write_aged(
            &v1,
            &format!("inputs/{}.json.partial-77", "1".repeat(64)),
            300,
            HOUR,
        ),
        write_aged(
            &v1,
            &format!("code/0123456789abcdef-{}.wscode.partial-55", "2".repeat(40)),
            64,
            HOUR,
        ),
        write_aged(&v1, "ptx/33333333333333333333.ptx.partial-9", 64, HOUR),
    ];
    let foreign = v1.join(format!("digests/{}.partial-4321", "f".repeat(32)));
    std::fs::write(&foreign, "my notes\n").unwrap();

    for limit in [["--max-bytes", "10G"], ["--max-age", "3650"]] {
        let pruned = cache_json(&cache, &["cache", "prune", limit[0], limit[1]]);
        for p in &partials {
            assert!(!p.exists(), "{limit:?} kept {}: {pruned}", p.display());
        }
        assert_eq!(std::fs::read_to_string(&foreign).unwrap(), "my notes\n");
        assert!(model.join("model.rs").is_file(), "{pruned}");
        // the next round plants them again
        for p in &partials {
            let rel = p.strip_prefix(&v1).unwrap().to_str().unwrap();
            write_aged(&v1, rel, 64, HOUR);
        }
    }
}

/// Concurrent cold-cache stress test: multiple rounds of simultaneous `warpspec check` processes
/// sharing a brand-new empty cache directory must all install/share `v1/bundled/<hash>` cleanly
/// with zero `missing embedded files` or lock failures
#[test]
fn concurrent_cold_bundled_extraction_succeeds_across_many_processes() {
    // 6 concurrent debug warpspec processes stay well within a 16 GB runner's RAM budget while
    // repeating across 3 fresh cold caches exercises 18 racing extractions
    const WORKERS: usize = 6;
    const ROUNDS: usize = 3;
    let t = tempfile::tempdir().unwrap();
    let tla = spec(t.path(), "ColdBundled", 4);
    for round in 0..ROUNDS {
        let cache = t.path().join(format!("cold-cache-{round}"));
        let outputs = race(
            || {
                let mut cmd = check_cmd(&tla, &cache);
                cmd.args(["--threads", "1"]);
                cmd
            },
            WORKERS,
        );
        for (i, o) in outputs.iter().enumerate() {
            assert_eq!(
                o.status.code(),
                Some(0),
                "round {round} worker {i} failed: stdout={} stderr={}",
                stdout(o),
                String::from_utf8_lossy(&o.stderr)
            );
            let v = json(o);
            assert_eq!(v["result"], "ok", "round {round} worker {i}: {v}");
        }
        let bundled_dir = only_file(&layout(&cache).join("bundled"));
        assert!(bundled_dir.join(".complete").is_file());
        assert!(bundled_dir.join("gen/modules/Bags.tla").is_file());
    }
}

/// A malformed non-ASCII `generated.lowered` hash in `v1/inputs/*.json` (where byte index 20 falls
/// inside a multibyte UTF-8 character) must never panic when slicing; it is rejected as a cache
/// miss/foreign record and kept
#[test]
fn malformed_lowered_hash_in_inputs_record_does_not_panic() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let tla = spec(t.path(), "CorruptLower", 4);
    let mut cmd = check_cmd(&tla, &cache);
    cmd.args(["--threads", "1"]);
    run_ok(&mut cmd);

    let record = only_file(&layout(&cache).join("inputs"));
    let mut data: Value = serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
    data["generated"]["lowered"] = Value::String(format!("{}é{}", "0".repeat(19), "0".repeat(43)));
    let corrupted = serde_json::to_string(&data).unwrap();
    std::fs::write(&record, &corrupted).unwrap();

    let mut cmd = check_cmd(&tla, &cache);
    cmd.args(["--threads", "1"]);
    let o = cmd.output().unwrap();
    assert_eq!(
        o.status.code(),
        Some(0),
        "malformed lowered panicked or failed: stdout={} stderr={}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    let v = json(&o);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(
        std::fs::read_to_string(&record).unwrap(),
        corrupted,
        "foreign/malformed inputs record was overwritten"
    );
}

/// A symlink `v1/targets/<hash>/release -> external` inside an otherwise stamped target directory
/// must be refused before invoking `cargo`, so no rustc build artifact can escape the cache
/// directory
#[cfg(unix)]
#[test]
fn symlinked_release_in_stamped_target_dir_is_refused_before_cargo() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let tla = spec(t.path(), "TargetSymlink", 4);
    let mut warmup = check_cmd(&tla, &cache);
    warmup.args(["--threads", "1"]);
    run_ok(&mut warmup);

    let runtime_hash = only_file(&layout(&cache).join("bundled"))
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .to_string();
    let target_dir = layout(&cache).join("targets").join(&runtime_hash);
    std::fs::create_dir_all(&target_dir).unwrap();
    std::fs::write(
        target_dir.join(".warpspec-target"),
        format!("warpspec-host-target\n{runtime_hash}\n"),
    )
    .unwrap();
    let external = t.path().join("external-target");
    std::fs::create_dir(&external).unwrap();
    symlink(&external, target_dir.join("release")).unwrap();

    let mut cmd = bare(&[
        "check",
        "--cpu",
        "--cpu-backend",
        "rustc",
        "--build-only",
        "--threads",
        "1",
        "--json",
        "--cache-dir",
    ]);
    cmd.arg(&cache).arg(&tla);
    let o = cmd.output().unwrap();
    assert_eq!(
        o.status.code(),
        Some(1),
        "symlinked target dir should be refused: {}",
        stdout(&o)
    );
    let v = json(&o);
    let msg = v["error"]["message"].as_str().unwrap_or_default();
    assert!(
        msg.contains("contaminated or symlinked build directory"),
        "{v}"
    );
    assert!(
        std::fs::read_dir(&external).unwrap().next().is_none(),
        "cargo wrote into external symlink target"
    );
}

/// A foreign `.ptx` file inside `v1/models/<key>/ptx-out/`, a foreign `notes.md` inside a stamped
/// `v1/tmp/gen-*` scratch dir, and a user `tmp/export-42-500-4/report.csv` directory must all be
/// classified as `other` and survive both `cache prune --max-bytes 0` and `cache clean --all`
#[test]
fn foreign_ptx_out_and_scratch_files_survive_prune_and_clean() {
    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let v1 = layout(&cache);
    let key = "a".repeat(20);
    let model = v1.join("models").join(&key);
    std::fs::create_dir_all(model.join("ptx-out")).unwrap();
    std::fs::write(
        model.join(".warpspec-model"),
        format!("warpspec-model\n{key}\n"),
    )
    .unwrap();
    let foreign_ptx = model.join("ptx-out/experiment.ptx");
    std::fs::write(&foreign_ptx, "// user source\n").unwrap();

    let scratch_dir = v1.join("tmp/gen-42-500-4");
    std::fs::create_dir_all(&scratch_dir).unwrap();
    std::fs::write(
        scratch_dir.join(".warpspec-scratch"),
        "warpspec-scratch\ngen-42-500-4\n",
    )
    .unwrap();
    let foreign_scratch = scratch_dir.join("notes.md");
    std::fs::write(&foreign_scratch, "user note\n").unwrap();

    let legacy_scratch = cache.join("tmp/export-42-500-4/report.csv");
    std::fs::create_dir_all(legacy_scratch.parent().unwrap()).unwrap();
    std::fs::write(&legacy_scratch, "do not remove\n").unwrap();

    let pruned = cache_json(&cache, &["cache", "prune", "--max-bytes", "0"]);
    assert_eq!(pruned["removed_count"], 0, "{pruned}");
    let cleaned = cache_json(&cache, &["cache", "clean", "--all"]);
    assert_eq!(cleaned["removed_count"], 0, "{cleaned}");

    assert_eq!(
        std::fs::read_to_string(&foreign_ptx).unwrap(),
        "// user source\n"
    );
    assert_eq!(
        std::fs::read_to_string(&foreign_scratch).unwrap(),
        "user note\n"
    );
    assert_eq!(
        std::fs::read_to_string(&legacy_scratch).unwrap(),
        "do not remove\n"
    );
}

/// A rustc wrapper the caller names, in the environment or in a cargo config above the cache,
/// never runs in the nested runner build. A wrapper such as kache writes its own files into the
/// build directory, which the next model's build then refused as contaminated
#[cfg(unix)]
#[test]
fn rustc_runner_builds_ignore_the_callers_rustc_wrapper() {
    use std::os::unix::fs::PermissionsExt;

    let t = tempfile::tempdir().unwrap();
    let cache = t.path().join("cache");
    let ran = t.path().join("wrapper-ran");
    let wrapper = t.path().join("wrapper.sh");
    std::fs::write(
        &wrapper,
        format!(
            "#!/bin/sh\necho \"$@\" >> '{}'\nexec \"$@\"\n",
            ran.display()
        ),
    )
    .unwrap();
    std::fs::set_permissions(&wrapper, std::fs::Permissions::from_mode(0o755)).unwrap();
    // cargo reads this config from the nested build's directory under the cache
    std::fs::create_dir(t.path().join(".cargo")).unwrap();
    std::fs::write(
        t.path().join(".cargo/config.toml"),
        format!(
            "[build]\nrustc-wrapper = '{0}'\nrustc-workspace-wrapper = '{0}'\n",
            wrapper.display()
        ),
    )
    .unwrap();
    let a = spec(t.path(), "WrappedA", 3);
    let b = spec(t.path(), "WrappedB", 4);

    // the first build sees the wrapper only in the cargo config, the second in both
    for (tla, n, in_env) in [(&a, 3, false), (&b, 4, true)] {
        let mut cmd = bare(&[
            "check",
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--json",
            "--cache-dir",
        ]);
        cmd.arg(&cache).arg(tla);
        for var in [
            "RUSTC_WRAPPER",
            "CARGO_BUILD_RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER",
        ] {
            if in_env {
                cmd.env(var, &wrapper);
            } else {
                cmd.env_remove(var);
            }
        }
        let out = json(&run_ok(&mut cmd));
        assert_eq!(counts(&out).0, n, "{out}");
        assert_eq!(out["cache"]["hit"], false, "{out}");
        assert!(
            !ran.exists(),
            "the nested build ran the caller's rustc wrapper: {}",
            std::fs::read_to_string(&ran).unwrap_or_default()
        );
    }
}
