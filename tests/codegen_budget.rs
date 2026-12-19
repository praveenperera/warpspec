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
        .stderr(std::process::Stdio::piped())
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
    budget(spec, "--max-temps", "5", None);
    for n in ["6", "0"] {
        budget(spec, "--max-temps", n, Some((101, 101, 101)));
    }
}

#[test]
fn generated_bytes_are_checked_before_search() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Many.tla");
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
        dir.path().join("Many.cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    budget(&spec, "--max-code-mb", "1", None);
    budget(&spec, "--max-code-mb", "4", Some((1201, 1201, 2)));
    budget(
        Path::new("tests/specs/WidenCount.tla"),
        "--max-code-mb",
        "0",
        Some((101, 101, 101)),
    );
}

/// A fold over SUBSET must not expand without bound even when the engine
/// cannot check symmetry and liveness together
#[test]
fn snapshot_fold_stays_within_budget() {
    for (cfg, exit) in [("SnapshotFold", 0), ("SnapshotFoldUnfair", 13)] {
        let cfg = format!("specs/regress/{cfg}.cfg");
        let args = [
            "check",
            "specs/regress/SnapshotFold.tla",
            &cfg,
            "--cpu",
            "--json",
        ];
        let (status, usage) = measure(warpspec(&args), Duration::from_secs(60));
        assert!(usage.wall < Duration::from_secs(5));
        assert!(usage.max_rss_kib < 256 * 1024);
        let out = run(&args);
        let v = json(&out);
        assert_eq!(status, out.status);
        if v["result"] == "stopped" {
            assert_eq!(status.code(), Some(1), "{v}");
            assert_eq!(v["cpu_backend"], "interp");
            assert_eq!(v["error"]["reason"], "unsupported");
            assert!(v["stats"].is_null() && v["trace"].is_null());
        } else {
            assert_eq!(status.code(), Some(exit), "{v}");
            assert_eq!(counts(&v), (860, 1763, 9));
            if exit == 0 {
                assert!(v["trace"].is_null());
            } else {
                assert_eq!(v["violation"]["property"], "Terminates");
            }
        }
    }
}
