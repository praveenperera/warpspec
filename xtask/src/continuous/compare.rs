//! What one row reports. Admission, answers and dispatch are graded by
//! [`crate::bench::cli::completion`]; this module only names the subsystem each failed grade
//! points at, and screens wall time, memory and growth, which no grade covers

use super::panel::{Case, Family, Pool};
use crate::bench::cli::completion::{
    BuildReceipt, Capture, Change, Completion, Expected, Mode, Receipts, Reference, Required,
    Route, SearchReceipt, compare_dispatch, compare_expected, compare_search,
};
use crate::bench::cli::{CpuEngine, Verdict};
use color_eyre::eyre::Result;
use serde::Serialize;

#[derive(Debug, Clone, Copy, Serialize, PartialEq, Eq)]
pub enum Owner {
    #[serde(rename = "crates/gen")]
    Gen,
    #[serde(rename = "crates/interp")]
    Interp,
    #[serde(rename = "crates/store")]
    Store,
    #[serde(rename = "crates/tableau")]
    Tableau,
    #[serde(rename = "src/dispatch")]
    Dispatch,
}

#[derive(Debug, Serialize)]
pub struct Finding {
    pub mode: Mode,
    pub owner: Owner,
    pub metric: &'static str,
    pub delta: String,
}

impl Owner {
    pub fn finding(self, mode: Mode, metric: &'static str, delta: String) -> Finding {
        Finding {
            mode,
            owner: self,
            metric,
            delta,
        }
    }

    fn of_route(route: Route) -> Self {
        match route {
            Route::Startup => Self::Dispatch,
            Route::Engine(CpuEngine::Jit | CpuEngine::Rustc) => Self::Gen,
            Route::Engine(CpuEngine::Interp(_)) => Self::Interp,
        }
    }

    fn of_answer(expected: &Expected, route: Route) -> Self {
        match expected {
            Expected::Liveness => Self::Tableau,
            Expected::Success(_)
            | Expected::VariableSuccess
            | Expected::Safety
            | Expected::Timeout
            | Expected::Answer(_) => Self::of_route(route),
        }
    }
}

/// One binary's evidence, or why there is none
pub type Evidence<T> = Result<T, String>;

fn shown<T: ToString>(evidence: &Evidence<T>) -> String {
    match evidence {
        Ok(found) => found.to_string(),
        Err(why) => format!("no evidence: {why}"),
    }
}

/// The reference to grade against and its text, where `None` means no second binary was asked
fn referenced<T: ToString>(baseline: &Option<Evidence<T>>) -> (Reference<'_, T>, String) {
    match baseline {
        None => (Reference::Unrecorded, "no reference".into()),
        Some(evidence) => (Reference::Measured(evidence.as_ref().ok()), shown(evidence)),
    }
}

/// Grades a row's forced build, forced search and cold automatic search
pub fn admission(
    case: &Case,
    baseline: &Option<Evidence<Receipts>>,
    candidate: &Evidence<Receipts>,
) -> (Change, Vec<Finding>) {
    let (reference, before) = referenced(baseline);
    let change = compare_expected(reference, &case.oracle, candidate.as_ref().ok());
    let delta = format!("{before} -> {}", shown(candidate));
    let mut findings = Vec::new();
    match change {
        Change::Same | Change::Gained => {}
        Change::Lost => findings.push(Owner::Gen.finding(Mode::Jit, "admission", delta)),
        Change::Wider { from, to } => {
            findings.push(Owner::Gen.finding(Mode::Jit, "state_words", format!("{from} -> {to}")));
        }
        Change::AnswerChanged => {
            let owner = candidate
                .as_ref()
                .ok()
                .and_then(Receipts::automatic)
                .map_or(Owner::Dispatch, |search| {
                    Owner::of_answer(&case.oracle, search.route)
                });
            findings.push(owner.finding(
                Mode::Auto,
                "answer",
                format!("{delta}, expected {:?}", case.oracle),
            ));
        }
        Change::Undecided => {
            let (mode, owner) = match candidate.as_ref().map(Receipts::completion) {
                Ok(Completion::TimedOut) => (Mode::Jit, Owner::Gen),
                Ok(
                    Completion::Compiled { .. }
                    | Completion::Fallback(_)
                    | Completion::Interpreted
                    | Completion::Settled
                    | Completion::Refused,
                )
                | Err(_) => (Mode::Auto, Owner::Dispatch),
            };
            findings.push(owner.finding(mode, "evidence", delta));
        }
    }
    let route = |evidence: &Evidence<Receipts>| {
        let search = evidence.as_ref().ok().and_then(Receipts::automatic)?;
        Some(search.route)
    };
    if let (Some(from), Some(to)) = (baseline.as_ref().and_then(route), route(candidate))
        && !compare_dispatch(from, to).holds()
    {
        findings.push(Owner::Dispatch.finding(Mode::Auto, "engine", format!("{from} -> {to}")));
    }
    (change, findings)
}

/// Grades a row's forced interpreter search
pub fn interpreter(
    case: &Case,
    baseline: &Option<Evidence<SearchReceipt>>,
    candidate: &Evidence<SearchReceipt>,
) -> Option<Finding> {
    let (reference, before) = referenced(baseline);
    let change = compare_search(
        Required::Interp,
        reference,
        &case.oracle,
        candidate.as_ref().ok(),
    );
    let (owner, metric) = match change {
        Change::Same | Change::Gained => return None,
        Change::Lost | Change::Wider { .. } => (Owner::Dispatch, "engine"),
        Change::AnswerChanged => (
            candidate
                .as_ref()
                .map_or(Owner::Interp, |r| Owner::of_answer(&case.oracle, r.route)),
            "answer",
        ),
        Change::Undecided => (Owner::Interp, "evidence"),
    };
    Some(owner.finding(
        Mode::Interp,
        metric,
        format!("{before} -> {}", shown(candidate)),
    ))
}

/// What a process that finished its job cost. A decline or a failure has no comparable cost
#[derive(Clone, Copy, Debug)]
struct Cost {
    wall_ms: f64,
    peak_kib: u64,
    owner: Owner,
}

impl Cost {
    fn of(mode: Mode, capture: &Capture) -> Option<Self> {
        let owner = match mode {
            Mode::Build => match BuildReceipt::parse(capture).ok()?.0 {
                BuildReceipt::Built => Owner::Gen,
                BuildReceipt::Declined(_)
                | BuildReceipt::Refused
                | BuildReceipt::Limit
                | BuildReceipt::Settled => return None,
            },
            Mode::Jit | Mode::Auto | Mode::Diagnostic | Mode::Interp => {
                Owner::of_route(SearchReceipt::parse(capture).ok()?.route)
            }
        };
        let process = capture.exited().ok()?;
        Some(Self {
            wall_ms: process.wall.as_secs_f64() * 1000.,
            peak_kib: process.peak_rss.0 / 1024,
            owner,
        })
    }
}

/// Flags one process that took far longer or held far more memory than the baseline's
pub fn costs(mode: Mode, baseline: &Capture, candidate: &Capture) -> Vec<Finding> {
    let (Some(old), Some(new)) = (Cost::of(mode, baseline), Cost::of(mode, candidate)) else {
        return Vec::new();
    };
    let mut findings = Vec::new();
    if new.wall_ms - old.wall_ms >= 50. && new.wall_ms >= 2. * old.wall_ms {
        findings.push(new.owner.finding(
            mode,
            "wall_ms",
            format!("{:.2} -> {:.2}", old.wall_ms, new.wall_ms),
        ));
    }
    if new.peak_kib.saturating_sub(old.peak_kib) >= 8192
        && new.peak_kib as f64 >= 1.5 * old.peak_kib as f64
    {
        findings.push(Owner::Store.finding(
            mode,
            "peak_kib",
            format!("{} -> {}", old.peak_kib, new.peak_kib),
        ));
    }
    findings
}

#[derive(Debug, Serialize)]
pub struct Growth {
    family: Family,
    from: u32,
    to: u32,
    wall_exponent: f64,
    rss_ratio: f64,
    bytes_per_step: f64,
}

impl std::fmt::Display for Growth {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "| {:?} {} → {} | {:.2} | {:.2}× |",
            self.family, self.from, self.to, self.wall_exponent, self.rss_ratio
        )
    }
}

pub fn growth(
    previous: (&Case, &Capture),
    next: (&Case, &Capture),
) -> Option<(Growth, Vec<Finding>)> {
    let ((left, a), (right, b)) = (previous, next);
    let (Pool::Scaling(family, from), Pool::Scaling(other, to)) = (left.pool, right.pool) else {
        return None;
    };
    if family != other || from >= to {
        return None;
    }
    let passed = |capture: &Capture| {
        let search = SearchReceipt::parse(capture).ok()?;
        (matches!(search.route, Route::Engine(CpuEngine::Interp(_)))
            && search.answer.result == Verdict::Ok)
            .then(|| Cost::of(Mode::Interp, capture))
            .flatten()
    };
    let (a, b) = (passed(a)?, passed(b)?);
    let (start, end) = (a.peak_kib, b.peak_kib);
    if start == 0 || a.wall_ms <= 0. || b.wall_ms <= 0. {
        return None;
    }
    let factor = f64::from(to) / f64::from(from);
    let wall_exponent = (b.wall_ms / a.wall_ms).ln() / factor.ln();
    let rss_ratio = end as f64 / start as f64;
    let bytes_per_step = (end as f64 - start as f64) * 1024. / f64::from(to - from);
    let mut findings = vec![];
    if matches!(family, Family::Invariants | Family::Depth) {
        if wall_exponent > 1.5 && b.wall_ms - a.wall_ms >= 50. {
            findings.push(Owner::Interp.finding(
                Mode::Interp,
                "wall_exponent",
                format!("{from} -> {to}: {wall_exponent:.2}"),
            ));
        }
        if end.saturating_sub(start) >= 8192
            && (family == Family::Invariants || bytes_per_step >= 256.)
        {
            findings.push(Owner::Store.finding(
                Mode::Interp,
                "rss_growth",
                format!("{start} -> {end} KiB ({bytes_per_step:.1} B/step)"),
            ));
        }
    }
    Some((
        Growth {
            family,
            from,
            to,
            wall_exponent,
            rss_ratio,
            bytes_per_step,
        },
        findings,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bench::cli::{Bytes, Exited, SearchTotals};
    use serde_json::{Value, json};
    use std::time::Duration;

    fn case(x: u32) -> Case {
        Case {
            id: format!("invariants{x}"),
            spec: "Spec.tla".into(),
            cfg: "Spec.cfg".into(),
            pool: Pool::Scaling(Family::Invariants, x),
            oracle: Expected::Success(SearchTotals {
                generated: 3,
                distinct: 2,
                depth: 2,
            }),
        }
    }

    fn report(engine: &str, words: u32) -> Value {
        json!({
            "schema_version":1, "version":"0.5.0", "result":"ok", "exit_code":0,
            "cpu_backend":engine, "threads":1,
            "compile":{"outcome":"compiled","state":{"words":words,"actions":1}},
            "stats":{"generated":3,"distinct":2,"depth":2},
            "simulation":null, "violation":null, "trace":null, "error":null,
            "timings":{"run_s":0.001,"total_s":0.01}
        })
    }

    fn built(words: u32) -> Value {
        let mut r = report("jit", words);
        r["result"] = json!("built");
        r["stats"] = Value::Null;
        r
    }

    fn capture(report: &Value, wall_ms: u64, peak_kib: u64) -> Capture {
        Capture::Exited(Exited {
            code: report["exit_code"].as_i64().unwrap() as i32,
            stdout: report.to_string(),
            wall: Duration::from_millis(wall_ms),
            peak_rss: Bytes(peak_kib * 1024),
        })
    }

    fn receipts(build: &Value, run: &Value, auto: &Value) -> Evidence<Receipts> {
        let c = |r| capture(r, 20, 8000);
        Receipts::parse(&c(build), &c(run), &c(auto)).map_err(|e| format!("{e:#}"))
    }

    fn compiled(words: u32) -> Evidence<Receipts> {
        receipts(&built(words), &report("jit", words), &report("jit", words))
    }

    fn metrics(findings: &[Finding]) -> Vec<(Owner, &'static str)> {
        findings.iter().map(|f| (f.owner, f.metric)).collect()
    }

    #[test]
    fn a_silent_fallback_with_the_right_answer_is_reported() {
        let mut auto = report("interp", 1);
        auto["compile"] = Value::Null;
        auto["tier0"] = json!({"outcome":"fallback","fallback_kind":"declined"});
        let mut declined = report("jit", 1);
        declined["result"] = json!("stopped");
        declined["exit_code"] = json!(1);
        declined["cpu_backend"] = Value::Null;
        declined["stats"] = Value::Null;
        declined["compile"] = json!({"outcome":"declined","reason":"tuple_key"});
        declined["error"] = json!({"kind":"generation","reason":"unsupported","message":"x"});
        let new = receipts(&declined, &declined, &auto);
        let (change, findings) = admission(&case(1), &Some(compiled(1)), &new);
        assert_eq!(change, Change::Lost);
        assert_eq!(
            metrics(&findings),
            [(Owner::Gen, "admission"), (Owner::Dispatch, "engine")]
        );
        // with no baseline there is nothing to lose, and the answer is right
        assert_eq!(admission(&case(1), &None, &new).0, Change::Same);
        let (change, findings) = admission(&case(1), &Some(new), &compiled(1));
        assert_eq!((change, findings.len()), (Change::Gained, 0));
    }

    #[test]
    fn each_failed_grade_names_its_subsystem() {
        let mut wrong = report("jit", 1);
        wrong["stats"]["depth"] = json!(1);
        let late = Receipts::parse(
            &capture(&built(1), 20, 8000),
            &Capture::TimedOut,
            &capture(&report("jit", 1), 20, 8000),
        )
        .map_err(|e| format!("{e:#}"));
        for (new, finding) in [
            (compiled(2), (Owner::Gen, "state_words")),
            (
                receipts(&built(1), &report("jit", 1), &wrong),
                (Owner::Gen, "answer"),
            ),
            (late, (Owner::Gen, "evidence")),
            (Err("timed out".into()), (Owner::Dispatch, "evidence")),
        ] {
            let (change, findings) = admission(&case(1), &Some(compiled(1)), &new);
            assert!(!change.holds());
            assert_eq!(metrics(&findings), [finding]);
        }
        let (change, _) = admission(&case(1), &Some(Err("changed inputs".into())), &compiled(1));
        assert_eq!(change, Change::Undecided);
    }

    #[test]
    fn a_forced_interpreter_must_interpret() {
        let run = |engine: &str| -> Evidence<SearchReceipt> {
            SearchReceipt::parse(&capture(&report(engine, 1), 20, 8000)).map_err(|e| e.to_string())
        };
        assert!(interpreter(&case(1), &None, &run("interp")).is_none());
        let finding = interpreter(&case(1), &None, &run("jit")).unwrap();
        assert_eq!((finding.owner, finding.metric), (Owner::Dispatch, "engine"));
        let finding = interpreter(&case(1), &Some(run("interp")), &Err("timed out".into()));
        assert_eq!(finding.unwrap().metric, "evidence");
    }

    #[test]
    fn costs_compare_only_finished_work_over_the_noise() {
        let old = capture(&report("jit", 1), 20, 8000);
        let new = capture(&report("interp", 1), 80, 18000);
        assert_eq!(
            metrics(&costs(Mode::Auto, &old, &new)),
            [(Owner::Interp, "wall_ms"), (Owner::Store, "peak_kib")]
        );
        let noise = capture(&report("jit", 1), 55, 14000);
        assert!(costs(Mode::Auto, &old, &noise).is_empty());
        assert!(costs(Mode::Build, &old, &new).is_empty());
        assert!(costs(Mode::Auto, &Capture::TimedOut, &new).is_empty());
    }

    #[test]
    fn local_exponent_and_retention() {
        let a = capture(&report("interp", 1), 25, 8192);
        let b = capture(&report("interp", 1), 100, 16384);
        let (curve, findings) = growth((&case(4), &a), (&case(8), &b)).unwrap();
        assert_eq!((curve.wall_exponent, curve.rss_ratio), (2., 2.));
        assert_eq!(
            metrics(&findings),
            [
                (Owner::Interp, "wall_exponent"),
                (Owner::Store, "rss_growth")
            ]
        );
        assert!(growth((&case(4), &a), (&case(8), &Capture::TimedOut)).is_none());
    }
}
