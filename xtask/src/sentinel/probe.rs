//! The reviewed models and what each must still do

use std::collections::BTreeMap;
use std::num::NonZeroU64;
use std::path::Path;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, ensure, eyre};
use serde::{Deserialize, Serialize};

use super::Area;
use crate::bench::cli::completion::{
    Capture, Change, Expected, Mode, Probe, Receipts, Reference, Required, Route, SearchReceipt,
    Words, compare_dispatch, compare_limit, compare_search,
};
use crate::bench::cli::{
    Answer, Bytes, CpuEngine, SearchTotals, Totals, TraceDigest, Verdict, Violation,
};

/// How long any one process may take
const LIMIT: Duration = Duration::from_secs(5);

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
    max_state_words: Words,
    expected: Reviewed,
}

/// What a model was reviewed to do
#[derive(Debug, Deserialize, Serialize)]
#[serde(
    tag = "result",
    rename_all = "snake_case",
    rename_all_fields = "snake_case"
)]
enum Reviewed {
    Ok {
        totals: SearchTotals,
    },
    /// An invariant fails in one state and `--continue` completes the counts
    Violation {
        totals: SearchTotals,
        property: String,
        trace: Vec<Step>,
        postcondition: Option<String>,
    },
}

#[derive(Debug, PartialEq, Eq, Deserialize, Serialize)]
struct Step {
    action: String,
    tla: BTreeMap<String, String>,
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
#[serde(deny_unknown_fields)]
pub(super) struct Size {
    pub cfg: String,
    totals: SearchTotals,
}

/// One question about a model, answered by its own processes
#[derive(Clone, Copy, Debug, Serialize)]
pub(super) enum Check {
    /// The JIT builds and runs the model within its word limit, and automatic selection as
    /// users get it does not give the compiled route up
    Completion,
    /// Automatic selection reaches the JIT when no interpreter races it
    Diagnostic,
    /// The interpreter gives the same answer
    Interp,
}

impl Check {
    pub const ALL: [Self; 3] = [Self::Completion, Self::Diagnostic, Self::Interp];
}

/// The parts of a report only `--continue` and a POSTCONDITION give
#[derive(Debug, Deserialize)]
struct Witness {
    violations: Option<Vec<Continued>>,
    postcondition: Option<Post>,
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
struct Post {
    checked: Vec<Checked>,
    error: Option<serde_json::Value>,
}

#[derive(Debug, Deserialize)]
struct Checked {
    name: String,
    outcome: String,
}

impl Reviewed {
    fn flags(&self) -> &'static [&'static str] {
        match self {
            Self::Ok { .. } => &[],
            Self::Violation { .. } => &["--continue"],
        }
    }

    fn expected(&self) -> Expected {
        match self {
            Self::Ok { totals } => Expected::Success(*totals),
            Self::Violation {
                totals,
                property,
                trace,
                postcondition: _,
            } => Expected::Answer(Answer {
                result: Verdict::Violation,
                exit_code: 12,
                violation: Some(Violation {
                    property: property.clone(),
                    kind: None,
                }),
                totals: Some(Totals::Search(*totals)),
                trace: Some(TraceDigest::of(
                    trace.iter().map(|s| (s.action.as_str(), &s.tla)),
                )),
            }),
        }
    }

    /// Requires the continued violations and the postcondition, which are no part of the
    /// [`Answer`] the completion grader compares
    fn witnessed(&self, capture: &Capture) -> Result<()> {
        let found: Witness = serde_json::from_str(capture.exited()?.stdout.trim())
            .wrap_err("no continued violations")?;
        let post = match found.postcondition.as_ref() {
            None => None,
            Some(post) => match post.checked.as_slice() {
                [check] if post.error.is_none() && check.outcome == "true" => Some(&check.name),
                _ => return Err(eyre!("the postcondition did not hold: {post:?}")),
            },
        };
        let (violation, expected) = match self {
            Self::Ok { .. } => (found.violations.as_ref().is_none_or(Vec::is_empty), None),
            Self::Violation {
                property,
                trace,
                postcondition,
                totals: _,
            } => (
                matches!(
                    found.violations.as_deref(),
                    Some([only]) if only.kind == "invariant"
                        && only.name == *property
                        && only.states == 1
                        && only.depth == trace.len() as u64
                        && only.trace_error.is_none()
                        && only.trace == *trace
                ),
                postcondition.as_ref(),
            ),
        };
        ensure!(violation, "expected {self:?}, got {:?}", found.violations);
        ensure!(
            post == expected,
            "expected postcondition {expected:?}, got {post:?}"
        );
        Ok(())
    }
}

fn require(change: Change, what: impl FnOnce() -> String) -> Result<()> {
    ensure!(change.holds(), "{change:?}: {}", what());
    Ok(())
}

fn shown<T: ToString>(evidence: &Result<T>) -> String {
    match evidence {
        Ok(found) => found.to_string(),
        Err(why) => format!("no evidence: {why:#}"),
    }
}

/// Runs a search that is no admission evidence and requires its engine and answer
fn engine(
    probe: &Probe<'_>,
    mode: Mode,
    required: Required,
    expected: &Expected,
) -> Result<(SearchReceipt, Capture)> {
    let capture = probe.capture(mode);
    let search = SearchReceipt::parse(&capture);
    require(
        compare_search(
            required,
            Reference::Unrecorded,
            expected,
            search.as_ref().ok(),
        ),
        || {
            format!(
                "expected {expected:?} on {required:?}, got {}",
                shown(&search)
            )
        },
    )?;
    Ok((search?, capture))
}

impl Model {
    pub fn check(&self, bin: &Path, dir: &Path, check: Check) -> Result<()> {
        let (spec, cfg) = (
            dir.join(format!("{}.tla", self.name)),
            dir.join(format!("{}.cfg", self.name)),
        );
        let probe = Probe {
            bin,
            spec: &spec,
            cfg: &cfg,
            limit: LIMIT,
            flags: self.expected.flags(),
            folder: None,
        };
        let expected = self.expected.expected();
        match check {
            Check::Completion => {
                let [build, jit, auto] =
                    [Mode::Build, Mode::Jit, Mode::Auto].map(|mode| probe.capture(mode));
                let receipts = Receipts::parse(&build, &jit, &auto);
                let limit = self.max_state_words;
                require(
                    compare_limit(limit, &expected, receipts.as_ref().ok()),
                    || {
                        format!(
                            "expected {expected:?} in {limit} words, got {}",
                            shown(&receipts)
                        )
                    },
                )?;
                let receipts = receipts?;
                let route = receipts
                    .automatic()
                    .ok_or_else(|| eyre!("the checker refused the model"))?
                    .route;
                require(
                    compare_dispatch(Route::Engine(CpuEngine::Jit), route),
                    || format!("automatic selection left the JIT for {route}"),
                )?;
                println!("{} {receipts}", self.name);
                self.expected.witnessed(&jit)?;
                self.expected.witnessed(&auto)
            }
            Check::Diagnostic => {
                let (_, capture) = engine(&probe, Mode::Diagnostic, Required::Jit, &expected)?;
                self.expected.witnessed(&capture)
            }
            Check::Interp => {
                let (_, capture) = engine(&probe, Mode::Interp, Required::Interp, &expected)?;
                self.expected.witnessed(&capture)
            }
        }
    }
}

impl Scaling {
    /// The median search time and the largest peak of three runs
    fn sample(&self, bin: &Path, dir: &Path, size: &Size) -> Result<(Duration, Bytes)> {
        let (spec, cfg) = (
            dir.join(format!("{}.tla", self.name)),
            dir.join(format!("{}.cfg", size.cfg)),
        );
        let probe = Probe {
            bin,
            spec: &spec,
            cfg: &cfg,
            limit: LIMIT,
            flags: &[],
            folder: None,
        };
        let expected = Expected::Success(size.totals);
        let run = || -> Result<_> {
            let (search, _) = engine(&probe, Mode::Interp, Required::Interp, &expected)
                .wrap_err_with(|| size.cfg.clone())?;
            ensure!(!search.search.is_zero(), "no search time for {}", size.cfg);
            Ok((search.search, search.peak_rss))
        };
        let mut runs = [run()?, run()?, run()?];
        runs.sort_by_key(|(search, _)| *search);
        let peak = runs.iter().map(|(_, rss)| rss.0).max().unwrap_or_default();
        Ok((runs[1].0, Bytes(peak)))
    }

    pub fn check(&self, bin: &Path, dir: &Path) -> Result<()> {
        let (small, base) = self.sample(bin, dir, &self.small)?;
        let (large, peak) = self.sample(bin, dir, &self.large)?;
        let ratio = large.as_secs_f64() / small.as_secs_f64();
        let growth = peak.0.saturating_sub(base.0).div_ceil(1024);
        let actual = format!(
            "interp {small:.3?} -> {large:.3?} ({ratio:.2}x), peak {} -> {} KiB (+{growth})",
            base.0 / 1024,
            peak.0 / 1024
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
    use serde_json::json;

    use super::*;

    #[test]
    fn a_wrong_continued_trace_or_postcondition_fails() {
        let manifest: Manifest =
            serde_json::from_str(include_str!("../../../specs/sentinel/manifest.json")).unwrap();
        let post = &manifest
            .models
            .iter()
            .find(|m| m.name == "Post")
            .unwrap()
            .expected;
        let step = |action: &str, x: &str| json!({"action": action, "tla": {"x": x}});
        let good = json!({
            "violations": [{
                "kind": "invariant", "name": "Safe", "depth": 3, "states": 1,
                "trace": [step("Initial predicate", "0"), step("Next", "1"), step("Next", "2")]
            }],
            "postcondition": {"checked": [{"name": "Done", "outcome": "true"}], "error": null}
        });
        let check = |report: &serde_json::Value| {
            post.witnessed(&Capture::Exited(crate::bench::cli::Exited {
                code: 12,
                stdout: report.to_string(),
                wall: LIMIT,
                peak_rss: Bytes(1),
            }))
        };
        check(&good).unwrap();
        for (path, value) in [
            ("/violations/0/trace/1/tla/x", json!("2")),
            ("/violations/0/name", json!("Other")),
            ("/violations/0/states", json!(2)),
            ("/violations", json!([])),
            ("/postcondition/checked/0/outcome", json!("false")),
            ("/postcondition", json!(null)),
        ] {
            let mut bad = good.clone();
            *bad.pointer_mut(path).unwrap() = value;
            assert!(check(&bad).is_err(), "{path}");
        }
        assert!(post.witnessed(&Capture::TimedOut).is_err());
    }
}
