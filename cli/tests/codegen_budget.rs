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

use harness::{counts, generator, json, repo, run};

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
        .expect("spawn tla-gpu-gen");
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
            panic!("tla-gpu-gen ran past {limit:?}");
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

/// A marker snapshot whose per-node snapshot is NULL or a record, summed by a fold over
/// `SUBSET` of a runtime set: the enum of every record once failed generation with "EXCEPT
/// on a non-function", and staging the fold per subset of the set took over 30 s and 1.5 GB
/// before it was lowered to one step per member
#[test]
fn snapshot_fold_generates_within_budget_and_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let mut cmd = Command::new(generator());
    cmd.arg(repo().join("specs/regress/SnapshotFold.tla"))
        .arg(repo().join("specs/regress/SnapshotFold.cfg"))
        .arg(dir.path().join("model.rs"));
    let (status, usage) = measure(cmd, Duration::from_secs(60));
    assert!(status.success(), "tla-gpu-gen failed: {status}");
    // a release build takes about 0.05 s and 12 MiB here
    assert!(
        usage.wall < Duration::from_secs(5),
        "generation took {:?}",
        usage.wall
    );
    assert!(
        usage.max_rss_kib < 256 * 1024,
        "generation peaked at {} KiB",
        usage.max_rss_kib
    );
    let model = std::fs::read_to_string(dir.path().join("model.rs")).expect("model.rs");
    assert!(
        model.contains("snap: [2 keys -> one of 1 records [bal:") && model.contains("] or NULL]"),
        "snap is not typed as a variant record: {}",
        model.lines().take(12).collect::<Vec<_>>().join("\n")
    );

    // TLC 2026.11.28, -workers 1: no error, 1763 generated, 860 distinct, depth 9, with
    // the liveness property checked
    let spec = Path::new("specs/regress/SnapshotFold.tla");
    for threads in ["1", "4"] {
        let out = run(&[
            "check",
            spec.to_str().expect("utf-8 path"),
            "--cpu",
            "--threads",
            threads,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(v["result"], "ok", "{v}");
        assert_eq!(counts(&v), (860, 1763, 9), "{threads} threads: {v}");
        assert!(
            v["model"]
                .as_str()
                .is_some_and(|m| m.contains("1 liveness checks")),
            "{v}"
        );
    }

    // without fairness on recording, TLC reports Terminates violated
    let out = run(&[
        "check",
        spec.to_str().expect("utf-8 path"),
        "specs/regress/SnapshotFoldUnfair.cfg",
        "--cpu",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(v["result"], "violation", "{v}");
    assert_eq!(v["violation"]["property"], "Terminates", "{v}");
}
