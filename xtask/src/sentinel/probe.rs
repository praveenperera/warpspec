use std::collections::BTreeMap;
use std::fs;
use std::num::NonZeroU64;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, bail, ensure, eyre};
use serde::{Deserialize, Serialize};
use xtask::fuzz::oracle::CpuBackend;
use xtask::util::{self, Waited};

use super::Area;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Manifest {
    pub models: Vec<Model>,
    pub scaling: Scaling,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Model {
    pub name: String,
    pub owner: String,
    pub area: Area,
    max_state_words: NonZeroU64,
    expected: Expected,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq)]
struct Counts {
    generated: u64,
    distinct: u64,
    depth: u64,
}

type State = BTreeMap<String, String>;

#[derive(Debug, Deserialize, Serialize)]
#[serde(tag = "result", rename_all = "snake_case")]
enum Expected {
    Ok(Counts),
    Violation {
        #[serde(flatten)]
        counts: Counts,
        property: String,
        trace: Vec<State>,
        postcondition: Option<String>,
    },
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Scaling {
    pub name: String,
    pub owner: String,
    pub small: Size,
    pub large: Size,
    max_time_ratio: NonZeroU64,
    max_rss_growth_kib: NonZeroU64,
}

#[derive(Deserialize, Serialize)]
pub(super) struct Size {
    pub cfg: String,
    #[serde(flatten)]
    counts: Counts,
}

#[derive(Clone, Copy, Debug, Serialize)]
pub(super) enum Probe {
    Build,
    Jit,
    Auto,
    Interp,
}

impl Probe {
    pub const ALL: [Self; 4] = [Self::Build, Self::Jit, Self::Auto, Self::Interp];

    fn backend(self) -> CpuBackend {
        match self {
            Self::Build | Self::Jit => CpuBackend::Jit,
            Self::Auto => CpuBackend::Auto,
            Self::Interp => CpuBackend::Interp,
        }
    }
}

#[derive(Debug, Deserialize, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Verdict {
    Built,
    Ok,
    Violation,
    Stopped,
    Error,
}

#[derive(Debug, Deserialize)]
#[serde(try_from = "String")]
struct Layout(NonZeroU64);

impl TryFrom<String> for Layout {
    type Error = String;

    fn try_from(value: String) -> std::result::Result<Self, Self::Error> {
        value
            .split_once(" words,")
            .and_then(|(n, _)| n.parse().ok())
            .map(Self)
            .ok_or_else(|| format!("missing state words in {value:?}"))
    }
}

#[derive(Clone, Copy)]
enum Required {
    Build(NonZeroU64),
    Jit(NonZeroU64),
    Interp,
}

#[derive(Debug, Deserialize)]
struct Report {
    result: Verdict,
    exit_code: i32,
    #[serde(flatten)]
    execution: Execution,
    stats: Option<Stats>,
    violation: Option<Violation>,
    violations: Option<Vec<Continued>>,
    trace: Option<Vec<Step>>,
    postcondition: Option<Post>,
}

#[derive(Debug, Deserialize)]
struct Execution {
    cpu_backend: Option<CpuBackend>,
    model: Option<Layout>,
    error: Option<serde_json::Value>,
    tier0: Option<Tier>,
    fallback_kind: Option<String>,
    #[serde(alias = "fallback_trap", alias = "trap_reason")]
    trap: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct Tier {
    outcome: String,
    fallback_kind: Option<String>,
    #[serde(alias = "fallback_trap", alias = "trap_reason")]
    trap: Option<serde_json::Value>,
    reason: Option<String>,
}

#[derive(Debug, Deserialize)]
struct Stats {
    #[serde(flatten)]
    counts: Counts,
    seconds: f64,
}

#[derive(Debug, Deserialize)]
struct Violation {
    property: String,
}

#[derive(Debug, Deserialize)]
struct Continued {
    kind: String,
    name: String,
    states: u64,
    depth: u64,
    trace: Vec<Step>,
    trace_error: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct Step {
    tla: State,
}

#[derive(Debug, Deserialize)]
struct Post {
    checked: Vec<Checked>,
    error: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct Checked {
    name: String,
    outcome: String,
}

impl Execution {
    fn require(&self, required: Required) -> Result<()> {
        let engine = match required {
            Required::Build(_) | Required::Jit(_) => CpuBackend::Jit,
            Required::Interp => CpuBackend::Interp,
        };
        let tier_ok = self.tier0.as_ref().is_none_or(|t| {
            engine == CpuBackend::Interp
                && t.outcome == "checked"
                && t.fallback_kind.is_none()
                && t.trap.is_none()
                && t.reason.is_none()
        });
        ensure!(
            self.cpu_backend == Some(engine)
                && self.error.is_none()
                && tier_ok
                && self.fallback_kind.is_none()
                && self.trap.is_none(),
            "expected {} without fallback/trap, got {self:?}",
            engine.name()
        );
        if let Required::Build(max) | Required::Jit(max) = required {
            let Layout(words) = self
                .model
                .as_ref()
                .ok_or_else(|| eyre!("missing JIT layout"))?;
            ensure!(
                *words <= max,
                "expected jit <= {max} state words, got jit {words}"
            );
        }
        Ok(())
    }
}

impl Report {
    fn verify(&self, required: Required, expected: &Expected) -> Result<()> {
        self.execution.require(required)?;
        if matches!(required, Required::Build(_)) {
            ensure!(
                self.result == Verdict::Built && self.exit_code == 0 && self.stats.is_none(),
                "expected built/0 without search, got {self:?}"
            );
            return Ok(());
        }
        let counts = match expected {
            Expected::Ok(counts) => {
                ensure!(
                    self.result == Verdict::Ok
                        && self.exit_code == 0
                        && self.violation.is_none()
                        && self.violations.as_ref().is_none_or(Vec::is_empty)
                        && self.trace.is_none()
                        && self.postcondition.is_none(),
                    "expected ok/0, got {self:?}"
                );
                counts
            }
            Expected::Violation {
                counts,
                property,
                trace,
                postcondition,
            } => {
                let matches_trace = |steps: &[Step]| steps.iter().map(|s| &s.tla).eq(trace);
                let Some([failure]) = self.violations.as_deref() else {
                    bail!(
                        "expected one continued violation of {property}, got {:?}",
                        self.violations
                    );
                };
                ensure!(
                    self.result == Verdict::Violation
                        && self.exit_code == 12
                        && self
                            .violation
                            .as_ref()
                            .is_some_and(|v| v.property == *property)
                        && failure.kind == "invariant"
                        && failure.name == *property
                        && failure.states == 1
                        && failure.depth == trace.len() as u64
                        && failure.trace_error.is_none()
                        && matches_trace(&failure.trace)
                        && self.trace.as_deref().is_none_or(matches_trace),
                    "expected {property}/12 trace={trace:?}, got {self:?}"
                );
                let post = match &self.postcondition {
                    None => None,
                    Some(p) => match p.checked.as_slice() {
                        [check] if p.error.is_none() && check.outcome == "true" => {
                            Some(&check.name)
                        }
                        _ => bail!("expected successful {postcondition:?}, got {p:?}"),
                    },
                };
                ensure!(
                    post == postcondition.as_ref(),
                    "expected postcondition {postcondition:?}, got {post:?}"
                );
                counts
            }
        };
        let actual = self.stats.as_ref().map(|s| s.counts);
        ensure!(
            actual == Some(*counts),
            "expected {counts:?}, got {actual:?}"
        );
        Ok(())
    }
}

fn execute(cmd: &mut Command) -> Result<Report> {
    cmd.env("WARPSPEC_TIER0", "off")
        .env("WARPSPEC_NO_GPU", "1")
        .args(["--cpu", "--threads", "1", "--json"]);
    let Waited::Done(out) = util::capture(cmd, Some(Duration::from_secs(5)))? else {
        bail!("timeout after 5s");
    };
    let report: Report = serde_json::from_str(&out.stdout)
        .wrap_err_with(|| format!("invalid report ({}) {}", out.status, out.stderr))?;
    ensure!(
        out.status.code() == Some(report.exit_code),
        "reported exit {}, actual {}",
        report.exit_code,
        out.status
    );
    Ok(report)
}

impl Model {
    pub fn check(&self, bin: &Path, dir: &Path, probe: Probe) -> Result<()> {
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .arg("check")
            .arg(format!("{}.tla", self.name))
            .args(["--cpu-backend", probe.backend().name()]);
        if matches!(probe, Probe::Build) {
            cmd.args(["--cache-dir", "build", "--build-only"]);
        } else {
            cmd.arg("--no-cache");
        }
        if matches!(self.expected, Expected::Violation { .. }) {
            cmd.arg("--continue");
        }
        let required = match probe {
            Probe::Build => Required::Build(self.max_state_words),
            Probe::Jit | Probe::Auto => Required::Jit(self.max_state_words),
            Probe::Interp => Required::Interp,
        };
        execute(&mut cmd)?.verify(required, &self.expected)
    }
}

impl Scaling {
    fn sample(&self, bin: &Path, dir: &Path, size: &Size) -> Result<(f64, u64)> {
        let mut cmd = Command::new("/usr/bin/time");
        cmd.current_dir(dir)
            .args(["-f", "%M", "-o", "rss"])
            .arg(bin)
            .arg("check")
            .arg(format!("{}.tla", self.name))
            .arg(format!("{}.cfg", size.cfg))
            .args(["--cpu-backend", "interp", "--no-cache"]);
        let report = execute(&mut cmd).wrap_err_with(|| size.cfg.clone())?;
        report.verify(Required::Interp, &Expected::Ok(size.counts))?;
        let seconds = report
            .stats
            .ok_or_else(|| eyre!("missing search time"))?
            .seconds;
        let rss = fs::read_to_string(dir.join("rss"))?
            .trim()
            .parse::<NonZeroU64>()?;
        ensure!(seconds > 0., "missing search time for {}", size.cfg);
        Ok((seconds, rss.get()))
    }

    pub fn check(&self, bin: &Path, dir: &Path) -> Result<()> {
        let median = |size| -> Result<_> {
            let mut samples = [
                self.sample(bin, dir, size)?,
                self.sample(bin, dir, size)?,
                self.sample(bin, dir, size)?,
            ];
            samples.sort_by(|a, b| a.0.total_cmp(&b.0));
            Ok((samples[1].0, samples.iter().map(|s| s.1).max().unwrap()))
        };
        let (small, base) = median(&self.small)?;
        let (large, peak) = median(&self.large)?;
        let ratio = large / small;
        let growth = peak.saturating_sub(base);
        let actual = format!(
            "interp {small:.6}s -> {large:.6}s ({ratio:.2}x), peak {base} -> {peak} KiB (+{growth})"
        );
        ensure!(
            ratio <= self.max_time_ratio.get() as f64 && growth <= self.max_rss_growth_kib.get(),
            "expected <= {}x and <= +{} KiB, got {actual}",
            self.max_time_ratio,
            self.max_rss_growth_kib
        );
        println!("{actual}");
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn continued_trace_must_match_even_without_a_top_level_copy() {
        let expected: Expected = serde_json::from_value(json!({
            "result":"violation","property":"Safe","generated":2,"distinct":2,"depth":2,
            "trace":[{"x":"0"},{"x":"1"}]
        }))
        .unwrap();
        let mut report = json!({
            "result":"violation","exit_code":12,"cpu_backend":"interp","violation":{"property":"Safe"},
            "stats":{"generated":2,"distinct":2,"depth":2,"seconds":0.1},
            "violations":[{"kind":"invariant","name":"Safe","depth":2,"states":1,
                "trace":[{"tla":{"x":"0"}},{"tla":{"x":"1"}}]}]
        });
        let check = |v| {
            serde_json::from_value::<Report>(v)
                .unwrap()
                .verify(Required::Interp, &expected)
        };
        check(report.clone()).unwrap();
        report["violations"][0]["trace"][1]["tla"]["x"] = json!("2");
        assert!(check(report).is_err());
    }

    #[test]
    fn matching_counts_cannot_hide_fallback_or_layout_loss() {
        let expected = Expected::Ok(Counts {
            generated: 9,
            distinct: 4,
            depth: 3,
        });
        let good = json!({"result":"ok","exit_code":0,"cpu_backend":"jit","model":"1 words, 2 slots",
            "stats":{"generated":9,"distinct":4,"depth":3,"seconds":0.1}});
        let check = |v| {
            serde_json::from_value::<Report>(v)
                .unwrap()
                .verify(Required::Jit(NonZeroU64::MIN), &expected)
        };
        check(good.clone()).unwrap();
        for (field, value) in [
            ("cpu_backend", json!("interp")),
            (
                "tier0",
                json!({"outcome":"fallback","fallback_kind":"declined"}),
            ),
            ("model", json!("2 words, 2 slots")),
            ("trap", json!("MixedKinds")),
            ("fallback_trap", json!("encoding")),
            ("result", json!("built")),
            (
                "stats",
                json!({"generated":9,"distinct":3,"depth":3,"seconds":0.1}),
            ),
        ] {
            let mut bad = good.clone();
            bad[field] = value;
            assert!(check(bad).is_err(), "{field}");
        }
    }
}
