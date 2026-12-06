//! What the soundness audit's modules share: a spec written to a temporary directory and the
//! CPU backends each check runs on
#![allow(dead_code)]

use std::path::{Path, PathBuf};

use serde_json::Value;

use crate::harness::{json, run};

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
                    assert_eq!(crate::harness::counts(v), want, "{at}: {v}");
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
