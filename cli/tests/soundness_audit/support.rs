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

/// A module `name` whose body is `text`, written under `dir`
pub fn write_module(dir: &Path, name: &str, text: &str) {
    std::fs::write(
        dir.join(format!("{name}.tla")),
        format!("---- MODULE {name} ----\n{text}\n====\n"),
    )
    .expect("write the module");
}

/// The exit code and output of `warpspec tlc -workers 1 -fp 0 args` run in `dir` on
/// `backend`, with no GPU
pub fn tlc(dir: &Path, backend: &str, args: &[&str]) -> (Option<i32>, String) {
    let mut full = vec!["tlc", "-workers", "1", "-fp", "0"];
    full.extend_from_slice(args);
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir)
        .args(&full)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", backend)
        .env("WARPSPEC_GEN", crate::harness::generator())
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .output()
        .expect("warpspec tlc runs");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    (out.status.code(), text)
}

/// The lines of `text` from the one starting `from` up to, not including, the first holding
/// `to` after it
pub fn between(text: &str, from: &str, to: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let Some(start) = lines.iter().position(|l| l.starts_with(from)) else {
        return String::new();
    };
    let end = lines[start..]
        .iter()
        .position(|l| l.contains(to))
        .map_or(lines.len(), |i| start + i);
    lines[start..end].join("\n")
}

/// The storage modes a check runs under: exact, `--compact` and `--spill`, the spill
/// directory under `dir`
pub fn modes(dir: &Path, name: &str) -> [Vec<String>; 3] {
    let spill = dir.join(format!("spill-{name}"));
    let compact = ["--compact", "16", "--skip-liveness"].map(String::from);
    let mut spilled: Vec<String> = ["--compact", "16", "--slots", "64", "--spill"]
        .map(String::from)
        .to_vec();
    spilled.push(arg(&spill).to_string());
    spilled.extend(["--spill-ram", "0", "--skip-liveness"].map(String::from));
    [Vec::new(), compact.to_vec(), spilled]
}

/// `tla`/`cfg` checked on `backend` with extra arguments `extra`, as JSON
pub fn check(
    tla: &Path,
    cfg: &Path,
    backend: &str,
    extra: &[String],
) -> (Option<i32>, serde_json::Value) {
    let mut args = vec![
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra.iter().map(String::as_str));
    let out = run(&args);
    (out.status.code(), json(&out))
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

/// Checks a full spec across both CPU backends and exact, compact, and spilled storage modes
pub fn check_all_modes(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let spill = dir.join(format!("spill-{name}"));
    let spill_s = arg(&spill).to_string();
    let modes: [(&str, &[&str]); 3] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
        ),
    ];
    for backend in BACKENDS {
        for (label, extra) in modes {
            if label == "spill" {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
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
            let v = json(&out);
            let at = format!("{name} {backend} {label}");
            assert_case(&at, out.status.code(), &v);
        }
    }
}

/// What TLC 2.19 answers on a [`Step`], and so what warpspec must
#[derive(Clone, Copy, Debug)]
pub enum Tlc {
    /// No error, with these distinct, generated and depth counts
    Holds((u64, u64, u64)),
    /// An error evaluating `Inv` in the second state (exit 76), which warpspec raises too
    Errs,
    /// An error evaluating `Inv` in the second state (exit 76), where warpspec cannot tell
    /// TLC's error from a value its encoding cannot hold, and stops as an overflow instead
    StopsUnsure,
}

/// A spec whose `VARIABLE v` steps from 0 to 1, with `CONSTANTS m, n, t` (`m = m`, `n = n`,
/// `t = A_t`), whose invariant is TRUE at `v = 0` and `inv` at `v = 1`
pub struct Step<'a> {
    pub name: &'a str,
    pub defs: &'a str,
    pub inv: &'a str,
    /// A second variable `f`: its initial value and its value after the step
    pub f: Option<(&'a str, &'a str)>,
    pub want: Tlc,
}

impl<'a> Step<'a> {
    /// The step case `name` checking `inv`
    pub fn new(name: &'a str, inv: &'a str, want: Tlc) -> Self {
        Self {
            name,
            defs: "",
            inv,
            f: None,
            want,
        }
    }

    /// The spec's `.tla` and `.cfg`
    fn spec(&self) -> (String, String) {
        let (vars, init, next) = match self.f {
            None => ("v".to_string(), "v = 0".to_string(), "v' = 1".to_string()),
            Some((f0, f1)) => (
                "v, f".to_string(),
                format!("v = 0 /\\ f = {f0}"),
                format!("v' = 1 /\\ f' = {f1}"),
            ),
        };
        let name = self.name;
        let defs = self.defs;
        let inv = self.inv;
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS m, n, t\nVARIABLES {vars}\n{defs}\nInit == {init}\nNext == {next}\nInv == IF v = 0 THEN TRUE ELSE {inv}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS\n m = m\n n = n\n t = A_t\n";
        (tla, cfg.to_string())
    }
}

/// Each step case gives TLC's answer, on both CPU backends in exact, compact and spilled
/// storage
pub fn steps_follow_tlc(dir: &Path, cases: &[Step<'_>]) {
    for case in cases {
        let (tla, cfg) = case.spec();
        check_all_modes(dir, case.name, &tla, &cfg, |at, code, v| {
            let kind = match case.want {
                Tlc::Holds(want) => {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                    assert_eq!(counts(v), want, "{at}: {v}");
                    return;
                }
                Tlc::Errs => "evaluation",
                Tlc::StopsUnsure => "encoding_overflow",
            };
            assert_eq!(code, Some(76), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            assert_eq!(trace[1]["tla"]["v"], "1", "{at}: {v}");
        });
    }
}

/// TLC's (distinct, generated, depth) where a check stopped: the final stats where the report
/// has them, else the totals where the search stopped (`runner.stopped_bfs`)
pub fn stopped_counts(v: &Value) -> (u64, u64, u64) {
    let s = if v["stats"].is_null() {
        &v["runner"]["stopped_bfs"]
    } else {
        &v["stats"]
    };
    let n = |k: &str| s[k].as_u64().unwrap_or_else(|| panic!("{k}: {v}"));
    (n("distinct"), n("generated"), n("depth"))
}
