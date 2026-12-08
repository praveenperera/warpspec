//! `cargo xtask verify compact`: checks the compact visited set (`store/src/cset.rs`) against
//! the 8-byte table. Runs each model with `gen-cpu-bfs` (or `gen-gpu-bfs` with `--gpu`)
//! twice, plain and with `--compact` sized for a target load (the fewest buckets that hold
//! the plain run's distinct count), and fails unless distinct, both generated counts, depth
//! and widest level agree
//!
//! A model is `NAME[:SLOTS[:FRONTIER]]`. SLOTS (and on the GPU FRONTIER) go to the plain
//! run; the compact run's level table gets the same SLOTS on the CPU and 2 x FRONTIER on
//! the GPU. `--wide` uses at least 2^28 buckets, the fixed 40-bit layout the big runs use
//! (17 GB). A load past what the chains hold (0.97 fails, 0.9 holds) stops the compact run
//! with table full, which counts as a failure. Under `TLAGPU_ARGS_ONLY` (the GPU suite's dry
//! pass) the host only checks each command line and prints nothing, so the compact run is
//! sized for one state and nothing is compared

use std::path::PathBuf;
use std::process::Command;
use std::str::FromStr;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::Value;

use crate::util::{self, last_chars, py_strip};

/// What a host run printed and whether it exited 0
#[derive(Clone, Debug, Default)]
pub struct HostOut {
    /// Whether it exited 0
    pub ok: bool,
    /// Its standard output
    pub stdout: String,
    /// Its standard error
    pub stderr: String,
}

/// Runs the host binary; the GPU suite's dry pass runs it in args-only mode
pub trait HostRun {
    /// Runs the host with `args`
    fn run_host(&mut self, args: &[String]) -> Result<HostOut>;
    /// Whether the host only checks its command lines (`TLAGPU_ARGS_ONLY`)
    fn args_only(&self) -> bool;
}

/// Runs a host binary directly, in args-only mode when `TLAGPU_ARGS_ONLY` is set
pub struct DirectHost {
    /// The host binary
    pub bin: PathBuf,
    /// Whether `TLAGPU_ARGS_ONLY` is set
    pub args_only: bool,
}

impl HostRun for DirectHost {
    fn run_host(&mut self, args: &[String]) -> Result<HostOut> {
        let c = util::capture_now(Command::new(&self.bin).args(args))?;
        Ok(HostOut {
            ok: c.status.success(),
            stdout: c.stdout,
            stderr: c.stderr,
        })
    }

    fn args_only(&self) -> bool {
        self.args_only
    }
}

/// A model to check and the plain run's table sizes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelSpec {
    /// The generated model's name
    pub name: String,
    /// The plain run's `--slots`
    pub slots: Option<u64>,
    /// The plain GPU run's `--frontier`
    pub frontier: Option<u64>,
}

impl FromStr for ModelSpec {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        let mut parts = s.split(':');
        let name = parts
            .next()
            .filter(|n| !n.is_empty())
            .ok_or_else(|| eyre!("{s:?} names no model"))?
            .to_string();
        let num = |p: Option<&str>| {
            p.map(|v| {
                v.parse::<u64>()
                    .map_err(|e| eyre!("{s:?}: {v:?} is not a size: {e}"))
            })
            .transpose()
        };
        let slots = num(parts.next())?;
        let frontier = num(parts.next())?;
        if parts.next().is_some() {
            bail!("{s:?}: a model is NAME[:SLOTS[:FRONTIER]]");
        }

        Ok(Self {
            name,
            slots,
            frontier,
        })
    }
}

/// Settings for one compact check
#[derive(Clone, Debug)]
pub struct CompactOpts {
    /// Run `gen-gpu-bfs` instead of `gen-cpu-bfs`
    pub gpu: bool,
    /// At least 2^28 buckets
    pub wide: bool,
    /// The target load
    pub load: f64,
}

/// Entries a bucket holds, as `cset::Geo::new` computes it
pub fn per_bucket(nb: u64) -> u64 {
    let k = 63 - u64::from(nb.leading_zeros());
    let rbits = if nb >= 1 << 28 { 36 } else { 64 - k };
    504 / (rbits + 4)
}

/// The fewest buckets whose own layout holds `distinct` states at `load`; the capacity
/// `nb * per_bucket(nb)` grows with `nb`, so a binary search finds it
pub fn buckets_for(distinct: u64, load: f64) -> u64 {
    let (mut lo, mut hi) = (16u64, 1u64 << 32);
    while lo < hi {
        let mid = (lo + hi) / 2;
        if (mid * per_bucket(mid)) as f64 * load >= distinct as f64 {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }

    lo
}

const KEYS: [&str; 5] = [
    "distinct",
    "generated_all",
    "generated_in_model",
    "depth",
    "widest_level",
];

fn run(
    host: &mut dyn HostRun,
    gpu: bool,
    model: &str,
    extra: &[String],
) -> Result<Result<Value, String>> {
    let mut args = vec![
        if gpu { "gen-gpu-bfs" } else { "gen-cpu-bfs" }.to_string(),
        "--model".into(),
        model.to_string(),
    ];
    args.extend_from_slice(extra);
    let out = host.run_host(&args)?;
    if !out.ok {
        return Ok(Err(last_chars(
            py_strip(&format!("{}{}", out.stdout, out.stderr)),
            300,
        )
        .to_string()));
    }

    if host.args_only() {
        return Ok(Ok(serde_json::json!({"distinct": 1})));
    }

    Ok(Ok(serde_json::from_str(&out.stdout).map_err(|e| {
        eyre!("{model}: the host's summary is not JSON: {e}")
    })?))
}

fn key_text(v: &Value, k: &str) -> Result<String> {
    v.get(k)
        .map(util::py_str)
        .ok_or_else(|| eyre!("the host's summary has no {k}"))
}

fn num(v: Option<&Value>) -> f64 {
    v.and_then(Value::as_f64).unwrap_or(0.0)
}

/// Checks each model; returns the report lines and how many models failed
pub fn compact_check(
    host: &mut dyn HostRun,
    opts: &CompactOpts,
    models: &[ModelSpec],
) -> Result<(Vec<String>, usize)> {
    let mut lines = Vec::new();
    let mut bad = 0;
    for spec in models {
        let m = &spec.name;
        let (plain_args, comp_args): (Vec<String>, Vec<String>) = match (spec.slots, opts.gpu) {
            (None, _) => (vec![], vec![]),
            (Some(slots), true) => {
                let frontier = spec
                    .frontier
                    .ok_or_else(|| eyre!("{m}: a GPU check needs NAME:SLOTS:FRONTIER"))?;
                (
                    vec![
                        "--slots".into(),
                        slots.to_string(),
                        "--frontier".into(),
                        frontier.to_string(),
                    ],
                    vec![
                        "--slots".into(),
                        (2 * frontier).to_string(),
                        "--frontier".into(),
                        frontier.to_string(),
                    ],
                )
            }
            (Some(slots), false) => {
                let a = vec!["--slots".into(), slots.to_string()];
                (a.clone(), a)
            }
        };
        let plain = match run(host, opts.gpu, m, &plain_args)? {
            Ok(v) => v,
            Err(e) => {
                lines.push(format!("{m}\tplain run failed: {e}"));
                bad += 1;
                continue;
            }
        };
        let d = plain
            .get("distinct")
            .and_then(Value::as_u64)
            .ok_or_else(|| eyre!("{m}: the plain run reported no distinct count"))?;
        let mut nb = buckets_for(d, opts.load);
        if opts.wide {
            nb = nb.max(1 << 28);
        }

        let mut args = comp_args;
        args.extend(["--compact".to_string(), nb.to_string()]);
        let comp = match run(host, opts.gpu, m, &args)? {
            Ok(v) => v,
            Err(e) => {
                lines.push(format!("{m}\tcompact run failed at {nb} buckets: {e}"));
                bad += 1;
                continue;
            }
        };
        if host.args_only() {
            continue;
        }

        let Some(c) = comp
            .get("extra")
            .ok_or_else(|| eyre!("{m}: the compact run's summary has no extra"))?
            .get("compact")
        else {
            lines.push(format!("{m}\tcompact run reported no compact table"));
            bad += 1;
            continue;
        };
        let p: Vec<String> = KEYS
            .iter()
            .map(|k| key_text(&plain, k))
            .collect::<Result<_>>()?;
        let q: Vec<String> = KEYS
            .iter()
            .map(|k| key_text(&comp, k))
            .collect::<Result<_>>()?;
        let same = KEYS.iter().all(|k| plain.get(*k) == comp.get(*k));
        lines.push(format!(
            "{m}\t{}\t{}\t{}\tbuckets {nb} load {:.3} {:.2} B/state\tplain {:.3} s compact {:.3} s",
            if same { "OK" } else { "MISMATCH" },
            p.join("/"),
            q.join("/"),
            num(c.get("load")),
            num(c.get("bytes_per_state")),
            num(plain.get("seconds")),
            num(comp.get("seconds")),
        ));
        bad += usize::from(!same);
    }

    Ok((lines, bad))
}
