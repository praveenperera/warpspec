use super::panel::{Case, Family, Oracle, Pool};
use super::probe::{Engine, Mode, Outcome, Sample, Verdict};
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
    pub owner: Owner,
    pub metric: &'static str,
    pub delta: String,
}

impl Owner {
    pub fn finding(self, metric: &'static str, delta: String) -> Finding {
        Finding {
            owner: self,
            metric,
            delta,
        }
    }
}

fn execution_owner(mode: Mode, outcome: &Outcome) -> Owner {
    match (mode, outcome) {
        (Mode::Build, _) => Owner::Gen,
        (_, Outcome::Answer { exit_code: 13, .. }) => Owner::Tableau,
        (
            _,
            Outcome::Answer {
                engine: Some(Engine::Interp),
                ..
            },
        )
        | (Mode::Interp, _) => Owner::Interp,
        (
            _,
            Outcome::Answer {
                engine: Some(Engine::Jit | Engine::Rustc),
                ..
            },
        )
        | (Mode::Jit, _) => Owner::Gen,
        _ => Owner::Dispatch,
    }
}

fn completion_change(mode: Mode, before: Option<&Outcome>, new: &Sample) -> Option<Finding> {
    use Outcome::*;
    let owner = execution_owner(mode, &new.outcome);
    match &new.outcome {
        Fault { detail } => Some(owner.finding("fault", format!("{before:?} -> {detail}"))),
        Timeout => Some(owner.finding(
            "timeout",
            format!("{before:?} -> {:.0} ms without answer", new.wall_ms),
        )),
        Declined { reason } if matches!(before, Some(Built { .. })) => {
            Some(Owner::Gen.finding("admission", format!("built -> declined: {reason}")))
        }
        Built { .. } | Declined { .. } => None,
        Answer { engine, .. } => {
            let expected = match (mode, before) {
                (Mode::Build, Some(Built { .. })) => {
                    return Some(
                        Owner::Gen.finding("admission", "built -> startup verdict".into()),
                    );
                }
                (
                    Mode::Auto,
                    Some(Answer {
                        engine: Some(Engine::Jit),
                        ..
                    }),
                )
                | (Mode::Jit, _) => Engine::Jit,
                (Mode::Interp, _) => Engine::Interp,
                (Mode::Auto | Mode::Build, _) => return None,
            };
            (*engine != Some(expected))
                .then(|| Owner::Dispatch.finding("engine", format!("{expected:?} -> {engine:?}")))
        }
    }
}

pub fn compare(case: &Case, mode: Mode, new: &Sample, old: Option<&Sample>) -> Vec<Finding> {
    use Outcome::*;
    let mut failures = Vec::new();
    let owner = execution_owner(mode, &new.outcome);
    let before = old.map(|s| &s.outcome);
    if let Some(Timeout | Fault { .. }) = before {
        failures.push(Owner::Dispatch.finding("incomplete_baseline", format!("{before:?}")));
    }
    match &new.outcome {
        Fault { .. } | Timeout | Declined { .. } => {}
        Built { state_words, .. } => {
            if let Some(Built {
                state_words: previous,
                ..
            }) = before
                && state_words > previous
            {
                failures
                    .push(Owner::Gen.finding("state_words", format!("{previous} -> {state_words}")))
            }
        }
        Answer {
            verdict,
            exit_code,
            counts,
            ..
        } => {
            let agrees = match case.oracle {
                Oracle::Success(expected) => *verdict == Verdict::Ok && *counts == Some(expected),
                Oracle::VariableSuccess => *verdict == Verdict::Ok,
                Oracle::Safety => matches!(
                    (verdict, exit_code),
                    (Verdict::Violation, 12) | (Verdict::Deadlock, 11)
                ),
                Oracle::Liveness => matches!((verdict, exit_code), (Verdict::Violation, 13)),
                Oracle::Timeout => *verdict != Verdict::Error,
            };
            if !agrees {
                let target = if case.oracle == Oracle::Liveness {
                    Owner::Tableau
                } else {
                    owner
                };
                failures.push(target.finding(
                    "oracle",
                    format!("{:?} -> {verdict:?}/{exit_code} {counts:?}", case.oracle),
                ));
            }
            if case.oracle == Oracle::Timeout && !matches!(before, Some(Answer { .. })) {
                failures.push(Owner::Dispatch.finding(
                    "unverified",
                    "no completed oracle or reference search".into(),
                ));
            }
            if let Some(Answer {
                verdict: v,
                exit_code: e,
                counts: c,
                ..
            }) = before
                && (v != verdict
                    || e != exit_code
                    || (case.oracle != Oracle::VariableSuccess && c != counts))
            {
                failures.push(owner.finding(
                    "parity",
                    format!("{v:?}/{e} {c:?} -> {verdict:?}/{exit_code} {counts:?}"),
                ));
            }
        }
    }
    failures.extend(completion_change(mode, before, new));
    if let Some(old) = old
        && matches!(
            (&old.outcome, &new.outcome),
            (Built { .. }, Built { .. }) | (Answer { .. }, Answer { .. })
        )
    {
        if new.wall_ms - old.wall_ms >= 50. && new.wall_ms >= 2. * old.wall_ms {
            failures.push(owner.finding(
                "wall_ms",
                format!("{:.2} -> {:.2}", old.wall_ms, new.wall_ms),
            ))
        }
        if let (Some(a), Some(b)) = (old.peak_kib, new.peak_kib)
            && b.saturating_sub(a) >= 8192
            && b as f64 >= 1.5 * a as f64
        {
            failures.push(Owner::Store.finding("peak_kib", format!("{a} -> {b}")))
        }
    }
    failures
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
    previous: (&Case, &Sample),
    next: (&Case, &Sample),
) -> Option<(Growth, Vec<Finding>)> {
    let ((left, a), (right, b)) = (previous, next);
    let (Pool::Scaling(family, from), Pool::Scaling(other, to)) = (left.pool, right.pool) else {
        return None;
    };
    if family != other || from >= to {
        return None;
    }
    for sample in [a, b] {
        if !matches!(
            sample.outcome,
            Outcome::Answer {
                engine: Some(Engine::Interp),
                verdict: Verdict::Ok,
                ..
            }
        ) {
            return None;
        }
    }
    let (start, end) = (a.peak_kib?, b.peak_kib?);
    if start == 0 || a.wall_ms <= 0. || b.wall_ms <= 0. {
        return None;
    }
    let factor = f64::from(to) / f64::from(from);
    let wall_exponent = (b.wall_ms / a.wall_ms).ln() / factor.ln();
    let rss_ratio = end as f64 / start as f64;
    let bytes_per_step = (end as f64 - start as f64) * 1024. / f64::from(to - from);
    let mut failures = vec![];
    if matches!(family, Family::Invariants | Family::Depth) {
        if wall_exponent > 1.5 && b.wall_ms - a.wall_ms >= 50. {
            failures.push(Owner::Interp.finding(
                "wall_exponent",
                format!("{from} -> {to}: {wall_exponent:.2}"),
            ));
        }
        if end.saturating_sub(start) >= 8192
            && (family == Family::Invariants || bytes_per_step >= 256.)
        {
            failures.push(Owner::Store.finding(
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
        failures,
    ))
}

#[cfg(test)]
mod tests {
    use super::super::panel::Counts;
    use super::*;

    fn case(x: u32) -> Case {
        Case {
            id: format!("invariants{x}"),
            spec: "Spec.tla".into(),
            cfg: "Spec.cfg".into(),
            pool: Pool::Scaling(Family::Invariants, x),
            oracle: Oracle::Success(Counts {
                generated: 3,
                distinct: 2,
                depth: 2,
            }),
        }
    }

    fn sample(engine: Engine, depth: u64, wall_ms: f64, peak_kib: u64) -> Sample {
        Sample {
            wall_ms,
            peak_kib: Some(peak_kib),
            outcome: Outcome::Answer {
                engine: Some(engine),
                counts: Some(Counts {
                    generated: 3,
                    distinct: 2,
                    depth,
                }),
                verdict: Verdict::Ok,
                exit_code: 0,
                search_ms: 1.0,
            },
        }
    }

    #[test]
    fn independent_alerts_for_a_silent_fallback() {
        let old = sample(Engine::Jit, 2, 20., 8000);
        let new = sample(Engine::Interp, 1, 80., 18000);
        let failures = compare(&case(1), Mode::Auto, &new, Some(&old));
        assert_eq!(
            failures.iter().map(|f| f.metric).collect::<Vec<_>>(),
            ["oracle", "parity", "engine", "wall_ms", "peak_kib"]
        );
        assert_eq!(failures[2].owner, Owner::Dispatch);
        let noise = sample(Engine::Jit, 2, 55., 14000);
        assert!(compare(&case(1), Mode::Auto, &noise, Some(&old)).is_empty());
    }

    #[test]
    fn admission_and_runtime_regressions_are_distinct() {
        let mut old = sample(Engine::Jit, 2, 40., 5000);
        old.outcome = Outcome::Built {
            state_words: 1,
            slots: 1,
        };
        for (outcome, metric) in [
            (
                Outcome::Built {
                    state_words: 2,
                    slots: 1,
                },
                "state_words",
            ),
            (
                Outcome::Declined {
                    reason: "domain".into(),
                },
                "admission",
            ),
            (
                Outcome::Fault {
                    detail: "trap".into(),
                },
                "fault",
            ),
        ] {
            let new = Sample {
                outcome,
                ..old.clone()
            };
            assert_eq!(
                compare(&case(2), Mode::Build, &new, Some(&old))[0].metric,
                metric
            );
        }
    }

    #[test]
    fn local_exponent_and_retention() {
        let a = sample(Engine::Interp, 2, 25., 8192);
        let b = sample(Engine::Interp, 2, 100., 16384);
        let (curve, alerts) = growth((&case(4), &a), (&case(8), &b)).unwrap();
        assert_eq!((curve.wall_exponent, curve.rss_ratio), (2., 2.));
        assert_eq!(
            alerts.iter().map(|f| f.metric).collect::<Vec<_>>(),
            ["wall_exponent", "rss_growth"]
        );
    }
}
