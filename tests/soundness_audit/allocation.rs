//! A fingerprint table or compact set the system refuses to allocate: the in-process JIT
//! runner allocated it infallibly, so the refusal aborted `warpspec` (SIGABRT, no output) where
//! the rustc runner reported it. Both now stop with the error in the report (exit 1)

#![cfg(target_os = "linux")]

use std::os::unix::process::CommandExt;

use tempfile::tempdir;

use crate::harness::{AUTO_COLD, ProbeOutrun, json, probe_answered, run, warpspec};
use crate::support::{BACKENDS, arg, write_spec};

const SPEC: &str = "---- MODULE Grid ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == \\/ x < 20 /\\ x' = x + 1 /\\ UNCHANGED y\n        \\/ y < 20 /\\ y' = y + 1 /\\ UNCHANGED x\nInv == x + y <= 40\n====\n";

/// `--slots 2^32` asks for a 32 GiB table and `--compact 2^32` for a 256 GiB set, past a 4 GiB
/// address space, so the run stops with the size it asked for. Tier 0 checks an exact
/// `--slots` run without the table, so a cold default check gives TLC's verdict instead, the
/// deadlock at x = y = 20 (exit 11, 841 generated, 441 distinct, depth 41), unless the JIT is
/// ready first and asks for the table
#[test]
fn a_table_the_system_refuses_stops_with_an_error() {
    let dir = tempdir().unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "Grid",
        SPEC,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let cases = [
        ("--slots", "the fingerprint table: 4294967296 entries"),
        (
            "--compact",
            "the --compact set: 4294967296 entries of 8 words",
        ),
    ];
    for b in BACKENDS {
        // the runner is built first, as building it takes more than the limit allows
        let built = run(&[
            "check",
            arg(&p),
            arg(&c),
            "--cpu",
            "--cpu-backend",
            b,
            "--build-only",
        ]);
        assert_eq!(built.status.code(), Some(0), "{b}: {built:?}");
        for (flag, what) in cases {
            let mut cmd = warpspec(&[
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                b,
                flag,
                "4294967296",
                "--json",
            ]);
            // SAFETY: setrlimit is a plain system call, safe between fork and exec
            unsafe {
                cmd.pre_exec(|| {
                    let four_gib = libc::rlimit {
                        rlim_cur: 4 << 30,
                        rlim_max: 4 << 30,
                    };
                    libc::setrlimit(libc::RLIMIT_AS, &four_gib);
                    Ok(())
                });
            }
            let out = cmd.output().expect("run warpspec");
            let v = json(&out);
            if b == AUTO_COLD
                && flag == "--slots"
                && probe_answered(&v, ProbeOutrun::Compiled, flag)
            {
                assert_eq!(out.status.code(), Some(11), "{b} {flag}: {v}");
                assert_eq!(v["result"], "deadlock", "{b} {flag}: {v}");
                let stop = crate::support::stop_totals(&v);
                let totals: Vec<_> = ["generated", "distinct", "depth"]
                    .iter()
                    .map(|k| stop[*k].as_u64())
                    .collect();
                assert_eq!(totals, [Some(841), Some(441), Some(41)], "{b} {flag}: {v}");
                continue;
            }
            assert_eq!(out.status.code(), Some(1), "{b} {flag}: {v}");
            assert_eq!(v["result"], "stopped", "{b} {flag}: {v}");
            assert_eq!(v["error"]["kind"], "runner", "{b} {flag}: {v}");
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(
                message.starts_with(what) && message.ends_with("which the system refused"),
                "{b} {flag}: {message}"
            );
        }
    }
}
