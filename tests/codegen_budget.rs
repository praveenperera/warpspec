//! Generator time and memory budgets on specs whose staging once grew without end, and their
//! checks against TLC's verdict and counts
//!
//! Unix only: the budgets are measured with `wait4`'s resource usage
#![cfg(unix)]

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use harness::{counts, json, run, warpspec};

/// How long the generator ran and its peak resident set, in KiB
struct Usage {
    wall: Duration,
    max_rss_kib: u64,
}

/// Runs `cmd` to completion, killing it past `limit`, with its wall time and peak memory
fn measure(mut cmd: Command, limit: Duration) -> (std::process::ExitStatus, Usage) {
    use std::os::unix::process::ExitStatusExt;

    let start = Instant::now();
    let child = cmd
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .expect("spawn warpspec");
    let pid = child.id() as libc::pid_t;
    let mut status = 0;
    // SAFETY: rusage is plain data the kernel fills
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        // SAFETY: `pid` is this test's own unreaped child, and both out-pointers are valid
        let r = unsafe { libc::wait4(pid, &mut status, libc::WNOHANG, &mut ru) };
        assert!(r >= 0, "wait4 failed: {}", std::io::Error::last_os_error());
        if r == pid {
            break;
        }
        if start.elapsed() > limit {
            // a staging blowup holds memory as it grows, so stop it rather than wait it out
            // SAFETY: the child has not been reaped, so `pid` is still its
            unsafe { libc::kill(pid, libc::SIGKILL) };
            // SAFETY: as above
            unsafe { libc::wait4(pid, &mut status, 0, &mut ru) };
            panic!("warpspec ran past {limit:?}");
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let wall = start.elapsed();
    // Linux reports the peak in KiB and macOS in bytes
    let rss = ru.ru_maxrss as u64;
    let max_rss_kib = if cfg!(target_os = "macos") {
        rss / 1024
    } else {
        rss
    };
    // the child was reaped by wait4, so std's handle has nothing left to wait on
    std::mem::forget(child);
    (
        std::process::ExitStatus::from_raw(status),
        Usage { wall, max_rss_kib },
    )
}

fn budget(spec: &Path, flag: &str, n: &str, expected: Option<(u64, u64, u64)>) {
    let out = run(&[
        "check",
        spec.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        flag,
        n,
    ]);
    let v = json(&out);
    assert!(v["trace"].is_null() && v["auto_widen"].is_null(), "{v}");
    if let Some(totals) = expected {
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(counts(&v), totals);
        assert_eq!(v["cpu_backend"], "jit");
        assert!(v["error"].is_null());
    } else {
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert_eq!(v["error"]["kind"], "capacity");
        assert!(v["stats"].is_null() && v["violation"].is_null());
    }
}

#[test]
fn temporary_limit_is_inclusive_and_zero_removes_it() {
    let spec = Path::new("tests/specs/WidenCount.tla");
    budget(spec, "--max-temps", "2", None);
    for n in ["3", "0"] {
        budget(spec, "--max-temps", n, Some((101, 101, 101)));
    }
}

/// The limit `gen` names where it stops is the least that admits the model
#[test]
fn a_generation_limit_names_the_least_that_admits_the_model() {
    let dir = tempfile::tempdir().unwrap();
    let spec = many(dir.path());
    let (cfg, out) = (spec.with_extension("cfg"), dir.path().join("out.rs"));
    let [spec, cfg, rust] = [&spec, &cfg, &out].map(|p| p.to_str().unwrap());
    for flag in ["--max-code-mb", "--max-temps"] {
        let limited = |n: u64| run(&["gen", spec, cfg, rust, flag, &n.to_string()]);
        let named = |n: u64| -> u64 {
            let stopped = limited(n);
            assert_eq!(stopped.status.code(), Some(1), "{flag} {n}");
            assert!(!out.exists(), "{flag} {n}");
            let why = String::from_utf8_lossy(&stopped.stderr).into_owned();
            let (_, rest) = why.split_once(&format!("raise {flag} to ")).expect(&why);
            let digits = rest.split(|c: char| !c.is_ascii_digit()).next().unwrap();
            digits.parse().expect(&why)
        };
        let least = named(1);
        assert!(least > 1, "{flag}: {least}");
        assert_eq!(named(least - 1), least, "{flag}");
        for n in [least, 0] {
            assert_eq!(limited(n).status.code(), Some(0), "{flag} {n}");
            std::fs::remove_file(&out).unwrap();
        }
    }
}

/// A spec with many successors, whose generated Rust is past 1 MiB
fn many(dir: &Path) -> std::path::PathBuf {
    let spec = dir.join("Many.tla");
    std::fs::write(
        &spec,
        r"---- MODULE Many ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ \E i \in 1..1200 : x' = i
====",
    )
    .unwrap();
    std::fs::write(
        dir.join("Many.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    spec
}

#[test]
fn generated_bytes_are_checked_before_search() {
    let dir = tempfile::tempdir().unwrap();
    let spec = many(dir.path());
    budget(&spec, "--max-code-mb", "1", None);
    budget(&spec, "--max-code-mb", "4", Some((1201, 1201, 2)));
    budget(
        Path::new("tests/specs/WidenCount.tla"),
        "--max-code-mb",
        "0",
        Some((101, 101, 101)),
    );
}

/// The generated model of a fold over SUBSET takes one stage per member, not one per subset
#[test]
fn a_fold_over_subset_generates_a_bounded_model() {
    let dir = tempfile::tempdir().unwrap();
    let model = dir.path().join("model.rs");
    let out = run(&[
        "gen",
        "specs/regress/SnapshotFold.tla",
        "specs/regress/SnapshotFold.cfg",
        model.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let bytes = std::fs::metadata(&model).unwrap().len();
    assert!((1..1 << 20).contains(&bytes), "{bytes} bytes");
}

/// Checking a fold over SUBSET stays within its time and memory, under symmetry and liveness
/// together, and gives TLC's counts and verdict on one thread and on four. Each check is
/// measured once its native code is cached, as an unoptimized Cranelift takes most of a first
/// run
#[test]
fn snapshot_fold_stays_within_budget() {
    for (cfg, exit, violated) in [
        ("SnapshotFold", 0, None),
        ("SnapshotFoldUnfair", 13, Some("Terminates")),
    ] {
        let cfg = format!("specs/regress/{cfg}.cfg");
        for threads in ["1", "4"] {
            let args = [
                "check",
                "specs/regress/SnapshotFold.tla",
                &cfg,
                "--cpu",
                "--json",
                "--threads",
                threads,
            ];
            let out = run(&args);
            let (status, usage) = measure(warpspec(&args), Duration::from_secs(60));
            assert!(usage.wall < Duration::from_secs(5), "{:?}", usage.wall);
            assert!(usage.max_rss_kib < 256 * 1024, "{} KiB", usage.max_rss_kib);
            let v = json(&out);
            assert_eq!(status, out.status);
            assert_eq!(status.code(), Some(exit), "{v}");
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(counts(&v), (860, 1763, 9));
            assert_eq!(v["violation"]["property"].as_str(), violated, "{v}");
            if violated.is_none() {
                assert!(v["trace"].is_null());
            }
        }
    }
}
