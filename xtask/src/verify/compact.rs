//! `cargo xtask verify compact`: checks the compact visited set (`store/src/cset.rs`) against
//! the 8-byte table. Runs each model with `gen-cpu-bfs` twice, plain and with `--compact` sized
//! for a target load (the fewest buckets that hold the plain run's distinct count), and fails
//! unless distinct, both generated counts, depth and widest level agree
//!
//! A model is `NAME[:SLOTS]`. SLOTS go to the plain run and to the compact run's level table.
//! `--wide` uses at least 2^28 buckets, the fixed 40-bit layout the big runs use (17 GB). A
//! load past what the chains hold (0.97 fails, 0.9 holds) stops the compact run with table
//! full, which counts as a failure

use std::path::Path;
use std::process::Command;
use std::str::FromStr;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::Value;

use crate::util::{self, last_chars, py_strip};

/// A model to check and its runs' table size
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModelSpec {
    /// The generated model's name
    pub name: String,
    /// Both runs' `--slots`
    pub slots: Option<u64>,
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
        let slots = parts
            .next()
            .map(|v| {
                v.parse::<u64>()
                    .map_err(|e| eyre!("{s:?}: {v:?} is not a size: {e}"))
            })
            .transpose()?;
        if parts.next().is_some() {
            bail!("{s:?}: a model is NAME[:SLOTS]");
        }

        Ok(Self { name, slots })
    }
}

/// Settings for one compact check
#[derive(Clone, Debug)]
pub struct CompactOpts {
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

fn run(host: &Path, model: &str, extra: &[String]) -> Result<Result<Value, String>> {
    let out = util::capture_now(
        Command::new(host)
            .args(["gen-cpu-bfs", "--model", model])
            .args(extra),
    )?;
    if !out.status.success() {
        return Ok(Err(last_chars(py_strip(&out.both()), 300).to_string()));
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

/// Checks each model with the `host` binary; returns the report lines and how many models failed
pub fn compact_check(
    host: &Path,
    opts: &CompactOpts,
    models: &[ModelSpec],
) -> Result<(Vec<String>, usize)> {
    let mut lines = Vec::new();
    let mut bad = 0;
    for spec in models {
        let m = &spec.name;
        let mut args: Vec<String> = spec
            .slots
            .map(|slots| ["--slots".to_string(), slots.to_string()])
            .into_iter()
            .flatten()
            .collect();
        let plain = match run(host, m, &args)? {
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

        args.extend(["--compact".to_string(), nb.to_string()]);
        let comp = match run(host, m, &args)? {
            Ok(v) => v,
            Err(e) => {
                lines.push(format!("{m}\tcompact run failed at {nb} buckets: {e}"));
                bad += 1;
                continue;
            }
        };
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
