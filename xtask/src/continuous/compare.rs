//! What one row reports. Admission, answers and dispatch are graded by
//! [`crate::bench::cli::completion`]; this module only names the subsystem each failed grade
//! points at, and screens wall time, memory and growth, which no grade covers

use super::panel::{Case, Family, Pool};
use crate::bench::cli::completion::{
    BuildReceipt, Capture, Change, Completion, Expected, Gap, Mode, Partial, Receipts, Reference,
    Required, Route, SearchReceipt, compare_dispatch, compare_expected, compare_partial,
    compare_search,
};
use crate::bench::cli::{CpuEngine, Totals, Verdict};
use color_eyre::eyre::Result;
use serde::Serialize;
use std::collections::BTreeMap;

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

/// What a second binary has to compare with
pub enum Before<T> {
    /// No second binary was asked
    Unasked,
    /// The saved report has no process of these inputs
    Unsampled(String),
    Ran(T),
}

/// The forced build, forced search and cold automatic search of one binary
pub struct Side {
    receipts: Evidence<Receipts>,
    partial: Partial,
    gaps: BTreeMap<Mode, Gap>,
}

impl Side {
    pub fn parse(build: &Capture, run: &Capture, auto: &Capture) -> Self {
        let partial = Partial::parse(build, run, auto);
        let gaps = Partial::MODES
            .into_iter()
            .zip([build, run, auto])
            .filter(|(mode, _)| !partial.shows(*mode))
            .filter_map(|(mode, capture)| Some((mode, Gap::of(capture)?)))
            .collect();
        Self {
            receipts: Receipts::parse(build, run, auto).map_err(|e| format!("{e:#}")),
            partial,
            gaps,
        }
    }

    fn conclusive(&self) -> Option<&Receipts> {
        self.receipts.as_ref().ok().filter(|r| r.is_conclusive())
    }
}

/// What a row reports: alerts fail the run, notes only say what the row could not show
#[derive(Debug, Default)]
pub struct Findings {
    pub alerts: Vec<Finding>,
    pub notes: Vec<Finding>,
}

/// Grades a row's forced build, forced search and cold automatic search.
///
/// A row whose reference gave no whole evidence passes on the candidate's own, if the oracle
/// settles the answer and no process got worse. A row whose gaps the manifest lists passes
/// without those processes, and its entry must go once one of them leaves evidence
pub fn admission(case: &Case, before: &Before<Side>, new: &Side) -> (Change, Findings) {
    let mut found = Findings::default();
    let candidate = new.receipts.as_ref().ok();
    let (old, was) = match before {
        Before::Unasked => (None, "no reference".into()),
        Before::Unsampled(why) => (None, format!("no evidence: {why}")),
        Before::Ran(old) => (Some(old), shown(&old.receipts)),
    };
    let delta = format!("{was} -> {}", shown(&new.receipts));
    let listed = case.known.as_ref().filter(|known| known.gaps() == new.gaps);
    let change = match (before, listed) {
        (Before::Unsampled(_), _) => Change::Undecided,
        (Before::Unasked | Before::Ran(_), Some(_)) => {
            let shows = |mode: &Mode| new.gaps.contains_key(mode) || new.partial.shows(*mode);
            if Partial::MODES.iter().all(shows) {
                let none = Partial::default();
                let old = old.map_or(&none, |old| &old.partial);
                compare_partial(old, &case.oracle, &new.partial)
            } else {
                Change::Undecided
            }
        }
        (Before::Unasked, None) => compare_expected(Reference::Unrecorded, &case.oracle, candidate),
        (Before::Ran(old), None) => match old.conclusive() {
            Some(old) => compare_expected(Reference::Measured(Some(old)), &case.oracle, candidate),
            None => match compare_expected(Reference::Unrecorded, &case.oracle, candidate) {
                Change::Same => compare_partial(&old.partial, &case.oracle, &new.partial),
                change @ (Change::Gained
                | Change::Lost
                | Change::Wider { .. }
                | Change::AnswerChanged
                | Change::Undecided) => change,
            },
        },
    };
    match change {
        Change::Same | Change::Gained => {
            if let Some(listed) = listed {
                found.notes.push(Owner::Dispatch.finding(
                    Mode::Auto,
                    "gap",
                    format!("known {:?}: {}", new.gaps, listed.reason),
                ));
            } else if old.is_some_and(|old| old.conclusive().is_none()) {
                let note = format!("only the oracle confirms the answer: {delta}");
                found
                    .notes
                    .push(Owner::Dispatch.finding(Mode::Auto, "reference", note));
            }
        }
        Change::Lost => found
            .alerts
            .push(Owner::Gen.finding(Mode::Jit, "admission", delta)),
        Change::Wider { from, to } => found.alerts.push(Owner::Gen.finding(
            Mode::Jit,
            "state_words",
            format!("{from} -> {to}"),
        )),
        Change::AnswerChanged => {
            let owner = new.partial.automatic().map_or(Owner::Dispatch, |search| {
                Owner::of_answer(&case.oracle, search.route)
            });
            found.alerts.push(owner.finding(
                Mode::Auto,
                "answer",
                format!("{delta}, expected {:?}", case.oracle),
            ));
        }
        Change::Undecided => {
            let (mode, owner) = match candidate.map(Receipts::completion) {
                Some(Completion::TimedOut) => (Mode::Jit, Owner::Gen),
                Some(
                    Completion::Compiled { .. }
                    | Completion::Fallback(_)
                    | Completion::Interpreted
                    | Completion::Settled
                    | Completion::Refused,
                )
                | None => (Mode::Auto, Owner::Dispatch),
            };
            found.alerts.push(owner.finding(mode, "evidence", delta));
        }
    }
    if let Some(known) = &case.known {
        let gone = known.gaps().into_keys();
        for mode in gone.filter(|mode| new.partial.shows(*mode)) {
            let why = "no longer a gap, so its entry in the manifest must go";
            found
                .alerts
                .push(Owner::Dispatch.finding(mode, "gap", why.into()));
        }
    }
    let route = |side: &Side| side.partial.automatic().map(|search| search.route);
    if let (Some(from), Some(to)) = (old.and_then(route), route(new))
        && !compare_dispatch(from, to).holds()
    {
        found
            .alerts
            .push(Owner::Dispatch.finding(Mode::Auto, "engine", format!("{from} -> {to}")));
    }
    (change, found)
}

/// Grades a row's forced interpreter search
pub fn interpreter(
    case: &Case,
    before: &Before<Evidence<SearchReceipt>>,
    candidate: &Evidence<SearchReceipt>,
) -> Findings {
    let (reference, was) = match before {
        Before::Unasked => (Reference::Unrecorded, "no reference".into()),
        Before::Unsampled(why) => (Reference::Measured(None), format!("no evidence: {why}")),
        Before::Ran(Ok(old)) => (Reference::Measured(Some(old)), old.to_string()),
        Before::Ran(missing @ Err(_)) => (Reference::Unrecorded, shown(missing)),
    };
    let change = compare_search(
        Required::Interp,
        reference,
        &case.oracle,
        candidate.as_ref().ok(),
    );
    let delta = format!("{was} -> {}", shown(candidate));
    let mut found = Findings::default();
    let (owner, metric) = match change {
        Change::Same | Change::Gained => {
            if matches!(before, Before::Ran(Err(_))) {
                let note = format!("only the oracle confirms the answer: {delta}");
                found
                    .notes
                    .push(Owner::Interp.finding(Mode::Interp, "reference", note));
            }
            return found;
        }
        Change::Lost | Change::Wider { .. } => (Owner::Dispatch, "engine"),
        Change::AnswerChanged => (
            candidate
                .as_ref()
                .map_or(Owner::Interp, |r| Owner::of_answer(&case.oracle, r.route)),
            "answer",
        ),
        Change::Undecided => (Owner::Interp, "evidence"),
    };
    found
        .alerts
        .push(owner.finding(Mode::Interp, metric, delta));
    found
}

/// What a process that finished its job cost. A decline or a failure has no comparable cost
#[derive(Clone, Copy, Debug)]
struct Cost {
    wall_ms: f64,
    peak_kib: u64,
    owner: Owner,
    /// The states a search visited, where it reports them
    totals: Option<Totals>,
}

impl Cost {
    fn of(mode: Mode, capture: &Capture) -> Option<Self> {
        let (owner, totals) = match mode {
            Mode::Build => match BuildReceipt::parse(capture).ok()?.0 {
                BuildReceipt::Built => (Owner::Gen, None),
                BuildReceipt::Declined(_)
                | BuildReceipt::Refused
                | BuildReceipt::Limit
                | BuildReceipt::Settled => return None,
            },
            Mode::Jit | Mode::Auto | Mode::Diagnostic | Mode::Interp => {
                let search = SearchReceipt::parse(capture).ok()?;
                (Owner::of_route(search.route), search.answer.totals)
            }
        };
        let process = capture.exited().ok()?;
        Some(Self {
            wall_ms: process.wall.as_secs_f64() * 1000.,
            peak_kib: process.peak_rss.0 / 1024,
            owner,
            totals,
        })
    }
}

/// The memory of a compile that only the candidate completes, as its forced build measures it.
///
/// The cold automatic search compiles beside the interpreter, so it holds that much more
/// whichever of them answers first
#[derive(Clone, Copy, Debug, Default)]
pub struct NewCompile {
    peak_kib: u64,
}

impl NewCompile {
    pub fn of(baseline: &Capture, candidate: &Capture) -> Self {
        let declined = baseline.exited().is_ok() && Cost::of(Mode::Build, baseline).is_none();
        match Cost::of(Mode::Build, candidate) {
            Some(build) if declined => Self {
                peak_kib: build.peak_kib,
            },
            Some(_) | None => Self::default(),
        }
    }
}

/// Flags one process that took far longer or held far more memory than the baseline's.
///
/// A model that draws random values does other work in each run, so two runs of it compare
/// only where they visited as many states
pub fn costs(
    case: &Case,
    mode: Mode,
    baseline: &Capture,
    candidate: &Capture,
    compile: NewCompile,
) -> Vec<Finding> {
    let (Some(old), Some(new)) = (Cost::of(mode, baseline), Cost::of(mode, candidate)) else {
        return Vec::new();
    };
    if matches!(case.oracle, Expected::VariableSuccess) && old.totals != new.totals {
        return Vec::new();
    }
    let mut findings = Vec::new();
    if new.wall_ms - old.wall_ms >= 50. && new.wall_ms >= 2. * old.wall_ms {
        findings.push(new.owner.finding(
            mode,
            "wall_ms",
            format!("{:.2} -> {:.2}", old.wall_ms, new.wall_ms),
        ));
    }
    if new.peak_kib.saturating_sub(old.peak_kib) >= 8192 + compile.peak_kib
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
    use super::super::panel::Known;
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
            limit_secs: None,
            known: None,
            folder: None,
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

    fn side(build: &Value, run: &Value, auto: &Value) -> Side {
        let c = |r| capture(r, 20, 8000);
        Side::parse(&c(build), &c(run), &c(auto))
    }

    fn compiled(words: u32) -> Side {
        side(&built(words), &report("jit", words), &report("jit", words))
    }

    fn metrics(findings: &[Finding]) -> Vec<(Owner, &'static str)> {
        findings.iter().map(|f| (f.owner, f.metric)).collect()
    }

    /// The forced build and search of a model the JIT does not support
    fn declined() -> Value {
        let mut declined = report("jit", 1);
        declined["result"] = json!("stopped");
        declined["exit_code"] = json!(1);
        declined["cpu_backend"] = Value::Null;
        declined["stats"] = Value::Null;
        declined["compile"] = json!({"outcome":"declined","reason":"tuple_key"});
        declined["error"] = json!({"kind":"generation","reason":"unsupported","message":"x"});
        declined
    }

    fn interpreted() -> Value {
        let mut auto = report("interp", 1);
        auto["compile"] = Value::Null;
        auto["tier0"] = json!({"outcome":"fallback","fallback_kind":"declined"});
        auto
    }

    /// The same processes, of which those in `modes` ran out of time
    fn late(build: &Value, run: &Value, auto: &Value, modes: &[Mode]) -> Side {
        let c = |mode, r| {
            if modes.contains(&mode) {
                Capture::TimedOut
            } else {
                capture(r, 20, 8000)
            }
        };
        Side::parse(
            &c(Mode::Build, build),
            &c(Mode::Jit, run),
            &c(Mode::Auto, auto),
        )
    }

    #[test]
    fn a_silent_fallback_with_the_right_answer_is_reported() {
        let new = || side(&declined(), &declined(), &interpreted());
        let (change, found) = admission(&case(1), &Before::Ran(compiled(1)), &new());
        assert_eq!(change, Change::Lost);
        assert_eq!(
            metrics(&found.alerts),
            [(Owner::Gen, "admission"), (Owner::Dispatch, "engine")]
        );
        // with no baseline there is nothing to lose, and the answer is right
        assert_eq!(
            admission(&case(1), &Before::Unasked, &new()).0,
            Change::Same
        );
        let (change, found) = admission(&case(1), &Before::Ran(new()), &compiled(1));
        assert_eq!((change, found.alerts.len()), (Change::Gained, 0));
    }

    #[test]
    fn each_failed_grade_names_its_subsystem() {
        let mut wrong = report("jit", 1);
        wrong["stats"]["depth"] = json!(1);
        let (build, run) = (built(1), report("jit", 1));
        for (new, finding) in [
            (compiled(2), (Owner::Gen, "state_words")),
            (side(&build, &run, &wrong), (Owner::Gen, "answer")),
            (
                late(&build, &run, &run, &[Mode::Jit]),
                (Owner::Gen, "evidence"),
            ),
            (
                late(&build, &run, &run, &[Mode::Auto]),
                (Owner::Dispatch, "evidence"),
            ),
        ] {
            let (change, found) = admission(&case(1), &Before::Ran(compiled(1)), &new);
            assert!(!change.holds());
            assert_eq!(metrics(&found.alerts), [finding]);
        }
        let unsampled = Before::Unsampled("changed inputs".into());
        let (change, _) = admission(&case(1), &unsampled, &compiled(1));
        assert_eq!(change, Change::Undecided);
    }

    #[test]
    fn a_reference_without_evidence_leaves_the_oracle_to_decide() {
        // an older report names no reason the decoder knows
        let mut unknown = declined();
        unknown["compile"] = Value::Null;
        let unread = || Before::Ran(side(&unknown, &unknown, &interpreted()));
        let (change, found) = admission(&case(1), &unread(), &compiled(1));
        assert!(change.holds() && found.alerts.is_empty());
        assert_eq!(metrics(&found.notes), [(Owner::Dispatch, "reference")]);

        let mut unsettled = case(1);
        unsettled.oracle = Expected::Timeout;
        assert_eq!(
            admission(&unsettled, &unread(), &compiled(1)).0,
            Change::Undecided
        );
        let mut wrong = report("jit", 1);
        wrong["stats"]["depth"] = json!(1);
        let wrong = side(&built(1), &wrong, &wrong);
        assert_eq!(
            admission(&case(1), &unread(), &wrong).0,
            Change::AnswerChanged
        );

        // what the reference did show still holds the candidate
        let run = report("jit", 1);
        let slow = || Before::Ran(late(&built(1), &run, &run, &[Mode::Auto]));
        let fallen = side(&declined(), &declined(), &interpreted());
        assert_eq!(admission(&case(1), &slow(), &fallen).0, Change::Lost);
        let wider = Change::Wider {
            from: 1.try_into().unwrap(),
            to: 2.try_into().unwrap(),
        };
        assert_eq!(admission(&case(1), &slow(), &compiled(2)).0, wider);
    }

    #[test]
    fn a_listed_row_passes_only_while_the_named_processes_do_not_finish() {
        let (build, run) = (built(1), report("jit", 1));
        let both = [Mode::Jit, Mode::Auto];
        let mut listed = case(1);
        listed.oracle = Expected::Timeout;
        listed.known = Some(Known {
            build: None,
            jit: Some(Gap::Timeout),
            auto: Some(Gap::Timeout),
            reason: "60 million states".into(),
        });
        let slow = || late(&build, &run, &run, &both);
        let grade = |old: Side, new: Side| {
            let (change, found) = admission(&listed, &Before::Ran(old), &new);
            (change, metrics(&found.alerts), metrics(&found.notes))
        };
        let known = vec![(Owner::Dispatch, "gap")];
        assert_eq!(grade(slow(), slow()), (Change::Same, vec![], known.clone()));
        assert_eq!(
            admission(&case(1), &Before::Ran(slow()), &slow()).0,
            Change::Undecided
        );

        // it finishes now, in one process or in both
        assert_eq!(
            grade(compiled(1), compiled(1)),
            (Change::Same, [known.clone(), known].concat(), vec![])
        );
        let (_, alerts, _) = grade(slow(), late(&build, &run, &run, &[Mode::Jit]));
        assert!(alerts.contains(&(Owner::Dispatch, "gap")));

        // a process that finished before, a crash, and a build that got worse are no exception
        assert_eq!(
            grade(late(&build, &run, &run, &[Mode::Jit]), slow()).0,
            Change::Undecided
        );
        let refused = side(&build, &declined(), &declined());
        assert_eq!(grade(slow(), refused).0, Change::Undecided);
        let crashed = Side::parse(
            &Capture::Faulted {
                detail: "signal".into(),
            },
            &Capture::TimedOut,
            &Capture::TimedOut,
        );
        assert_eq!(grade(slow(), crashed).0, Change::Undecided);
        let fallen = late(&declined(), &run, &run, &both);
        assert_eq!(grade(slow(), fallen).0, Change::Lost);
    }

    #[test]
    fn a_forced_interpreter_must_interpret() {
        let run = |engine: &str| -> Evidence<SearchReceipt> {
            SearchReceipt::parse(&capture(&report(engine, 1), 20, 8000)).map_err(|e| e.to_string())
        };
        let grade = |before, new| {
            let found = interpreter(&case(1), &before, &new);
            (metrics(&found.alerts), metrics(&found.notes))
        };
        assert_eq!(grade(Before::Unasked, run("interp")), (vec![], vec![]));
        let engine = vec![(Owner::Dispatch, "engine")];
        assert_eq!(grade(Before::Unasked, run("jit")), (engine, vec![]));
        let evidence = vec![(Owner::Interp, "evidence")];
        let late = || Err("timed out".to_string());
        assert_eq!(
            grade(Before::Ran(run("interp")), late()),
            (evidence, vec![])
        );
        let note = vec![(Owner::Interp, "reference")];
        assert_eq!(grade(Before::Ran(late()), run("interp")), (vec![], note));
    }

    #[test]
    fn costs_compare_only_finished_work_over_the_noise() {
        let old = capture(&report("jit", 1), 20, 8000);
        let new = capture(&report("interp", 1), 80, 18000);
        assert_eq!(
            metrics(&costs(
                &case(1),
                Mode::Auto,
                &old,
                &new,
                NewCompile::default()
            )),
            [(Owner::Interp, "wall_ms"), (Owner::Store, "peak_kib")]
        );
        let costs = |mode, old, new| costs(&case(1), mode, old, new, NewCompile::default());
        let noise = capture(&report("jit", 1), 55, 14000);
        assert!(costs(Mode::Auto, &old, &noise).is_empty());
        assert!(costs(Mode::Build, &old, &new).is_empty());
        assert!(costs(Mode::Auto, &Capture::TimedOut, &new).is_empty());
    }

    #[test]
    fn a_random_model_costs_only_as_much_as_it_visits() {
        let mut random = case(1);
        random.oracle = Expected::VariableSuccess;
        let run = |generated: u64, wall_ms| {
            let mut run = report("jit", 1);
            run["stats"]["generated"] = json!(generated);
            capture(&run, wall_ms, 8000)
        };
        let old = run(67529, 65);
        let slower = |case: &Case, new| {
            let found = costs(case, Mode::Jit, &old, &new, NewCompile::default());
            !found.is_empty()
        };
        assert!(!slower(&random, run(1538583, 272)));
        assert!(slower(&random, run(67529, 272)));
        assert!(slower(&case(1), run(1538583, 272)));
    }

    #[test]
    fn only_a_new_compile_may_hold_the_compilers_memory() {
        let build = |peak_kib| capture(&built(1), 1400, peak_kib);
        let none = capture(&declined(), 60, 26000);
        let auto = |engine: &str, peak_kib| capture(&report(engine, 1), 1600, peak_kib);
        let old = auto("interp", 31000);
        let grade =
            |compile, new: &Capture| metrics(&costs(&case(1), Mode::Auto, &old, new, compile));
        let compile = NewCompile::of(&none, &build(140000));
        // the interpreter may answer first, and the compiler ran all the same
        for engine in ["jit", "interp"] {
            assert_eq!(grade(compile, &auto(engine, 155000)), []);
            let growth = [(Owner::Store, "peak_kib")];
            assert_eq!(grade(compile, &auto(engine, 180000)), growth);
            for known in [
                NewCompile::of(&build(140000), &build(140000)),
                NewCompile::of(&none, &none),
                NewCompile::of(&Capture::TimedOut, &build(140000)),
            ] {
                assert_eq!(grade(known, &auto(engine, 155000)), growth);
            }
        }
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
