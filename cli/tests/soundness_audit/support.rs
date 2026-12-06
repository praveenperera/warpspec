//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{counts, json, run};

/// The CPU backends every audit case runs on
pub const BACKENDS: [&str; 2] = ["jit", "rustc"];

/// A spec's `.tla` and `.cfg` written under `dir` as `name`
pub fn write_spec(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let p = dir.join(format!("{name}.tla"));
    let c = dir.join(format!("{name}.cfg"));
    std::fs::write(&p, tla).expect("write the spec");
    std::fs::write(&c, cfg).expect("write the config");
    (p, c)
}

/// A path as the `&str` the harness's `run` takes
pub fn arg(p: &Path) -> &str {
    p.to_str().expect("a UTF-8 path")
}

/// The exit code and report of checking module `M` with `tla` and `cfg` beside the modules
/// `others`, on `backend` under each storage mode: exact, `--compact` and `--spill`, each
/// with the label it is reported by
pub fn check_modes(
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    backend: &str,
) -> Vec<(String, (Option<i32>, Value))> {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
    }
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let spill = dir.path().join("spill");
    let compact: &[&str] = &["--compact", "32", "--skip-liveness"];
    let spilled = [compact, &["--spill", arg(&spill), "--spill-ram", "0"]].concat();
    [
        ("exact", &[][..]),
        ("compact", compact),
        ("spill", &spilled),
    ]
    .into_iter()
    .map(|(mode, extra)| {
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        (format!("{backend} {mode}"), (out.status.code(), json(&out)))
    })
    .collect()
}

/// What TLC gives for a check, which every backend and storage mode must give too
#[derive(Clone, Copy, Debug)]
pub enum Verdict {
    /// No error, with these distinct and generated counts
    Ok(u64, u64),
    /// The invariant or property of this name violated, exit 12 or 13
    Violated(i32, &'static str),
    /// An error with this exit code: 75 evaluating, 77 a tautology, 151 the cfg
    Error(i32),
    /// An error with this exit code and the trace to the state it stops on, each state by
    /// the value TLC prints for the variable named first
    ErrorTrace(i32, &'static str, &'static [&'static str]),
    /// TLC stops with an error warpspec does not reproduce, so it refuses (exit 1) rather
    /// than answer
    Refused,
}

/// Asserts checking module `M` with `tla` and `cfg` beside `others` gives `want` on every
/// backend and storage mode, `what` naming the case
pub fn assert_verdict(what: &str, tla: &str, cfg: &str, others: &[(&str, &str)], want: Verdict) {
    assert_verdicts(what, tla, cfg, others, want, want);
}

/// Asserts as [`assert_verdict`] does, wanting `exact` from the exact search, which checks
/// liveness, and `compact` from `--compact` and `--spill`, which skip it
pub fn assert_verdicts(
    what: &str,
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    exact: Verdict,
    compact: Verdict,
) {
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, others, b) {
            let want = if at.ends_with("exact") {
                exact
            } else {
                compact
            };
            let at = format!("{what} on {at}");
            match want {
                Verdict::Ok(distinct, generated) => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    let (d, g, _) = counts(&v);
                    assert_eq!((d, g), (distinct, generated), "{at}: {v}");
                }
                Verdict::Violated(exit, name) => {
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["violation"]["property"], name, "{at}: {v}");
                }
                Verdict::Error(exit) => {
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                }
                Verdict::ErrorTrace(exit, var, states) => {
                    assert_eq!(code, Some(exit), "{at}: {v}");
                    assert_eq!(v["violation"], Value::Null, "{at}: {v}");
                    let trace: Vec<&str> = v["trace"]
                        .as_array()
                        .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                        .iter()
                        .map(|s| s["tla"][var].as_str().unwrap_or_default())
                        .collect();
                    assert_eq!(trace, states, "{at}: {v}");
                }
                Verdict::Refused => assert_eq!(code, Some(1), "{at}: {v}"),
            }
        }
    }
}
