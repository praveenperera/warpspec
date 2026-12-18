//! Publish a result only after the interpreter finishes all checks
use serde_json::json;
use std::process::ExitCode;
use warpspec_abi::finalization::OutputEvent;
use warpspec_interp::{
    FinalReport, PostconditionHeld, Postconditions, PropertyKind, StartupReport, Stats, Stop,
    Trace, Verdict,
};

pub struct Answer {
    verdict: Verdict,
    stats: Option<Stats>,
    trace: Option<Trace>,
    prints: Vec<Vec<String>>,
    backend: &'static str,
    decline: Option<String>,
    post: Postconditions,
}
impl Answer {
    pub fn settled(r: StartupReport) -> Self {
        Self {
            verdict: r.verdict,
            stats: None,
            trace: None,
            prints: r.prints,
            backend: "startup",
            decline: None,
            post: Postconditions::NotRun,
        }
    }
    pub fn finished(result: FinalReport, backend: &'static str, decline: Option<String>) -> Self {
        let mut r = result.report;
        for event in result.finalized.transcript.events() {
            if let OutputEvent::Print(line) = event {
                r.prints.push(line.clone())
            }
        }
        if let Some(rows) = result.finalized.alias {
            apply_alias(&mut r.verdict, r.trace.as_mut(), rows);
        }
        Self {
            stats: closing_stats(&r.verdict, r.stats),
            verdict: r.verdict,
            trace: r.trace,
            prints: r.prints,
            backend,
            decline,
            post: result.finalized.postconditions,
        }
    }
}

fn closing_stats(verdict: &Verdict, mut stats: Stats) -> Option<Stats> {
    use warpspec_interp::{InitStep, InitTotals, InvariantErrorAt};
    let totals = match verdict {
        // TLC prints no closing totals for a violation on an initial state
        Verdict::Violated { .. } | Verdict::PropertyViolated { .. } if stats.init.is_none() => {
            return None;
        }
        Verdict::InitError {
            at: InitStep::Incomplete | InitStep::Unprintable,
            ..
        } => return None,
        Verdict::InitError {
            at: InitStep::State(t),
            ..
        }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Initial(t),
            ..
        }
        | Verdict::InitPropertyError { totals: t, .. }
        | Verdict::InitTemporalError { totals: t, .. } => *t,
        _ => InitTotals::SoFar,
    };
    match totals {
        InitTotals::Unknown => return None,
        InitTotals::Replayed(n) => stats.generated = n,
        InitTotals::SoFar => {}
    }
    Some(stats)
}

fn apply_alias(
    verdict: &mut Verdict,
    trace: Option<&mut Trace>,
    rows: Vec<warpspec_interp::DisplayRow>,
) {
    let mut text = rows
        .iter()
        .map(|row| row.shown.text.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    let mut rows = rows.into_iter();
    let mut replace = |states: &mut serde_json::Value| {
        if let Some(states) = states.as_array_mut() {
            // the printer may have recovered only a prefix before the witness failed
            states.truncate(rows.len());
            for (s, row) in states.iter_mut().zip(&mut rows) {
                s["vars"] = row.shown.vars;
                s["tla"] = row.shown.tla;
            }
        }
    };
    if let Verdict::LivenessViolated { lasso, .. } = verdict {
        replace(&mut lasso.json["stem"]);
        replace(&mut lasso.json["cycle"]);
        if lasso.cycle == 1 {
            text.push_str(&format!("\nState {}: Stuttering", lasso.stem + 2));
        } else if let Some(action) = lasso.json["back_to"]["action"].as_str() {
            text.push_str(&format!("\nBack to state {}: <{action}>", lasso.stem + 1));
        }
        lasso.text = text;
    } else if let Some(t) = trace {
        replace(&mut t.json["trace"]);
        t.text = text;
    }
}
fn outcome(v: &Verdict) -> (u8, &'static str, String) {
    match v {
        Verdict::Passed => (0, "ok", "No error has been found.".into()),
        Verdict::Violated { invariant } => (
            12,
            "violation",
            format!("Invariant {invariant} is violated."),
        ),
        Verdict::Deadlock => (11, "deadlock", "Deadlock reached.".into()),
        Verdict::PropertyViolated { kind, property } => (
            if *kind == PropertyKind::SafetyTemporal {
                12
            } else {
                13
            },
            "violation",
            property.clone(),
        ),
        Verdict::LivenessViolated { property, .. } => (13, "violation", property.clone()),
        Verdict::NextError {
            cause,
            message,
            keep_call_stack,
            ..
        }
        | Verdict::ActionPropertyError {
            cause,
            message,
            keep_call_stack,
            ..
        } => {
            use warpspec_abi::check_order::{CheckMode, DoNextError};
            let site = if matches!(v, Verdict::NextError { .. }) {
                DoNextError::Next
            } else {
                DoNextError::ActionProperty
            };
            (
                site.repeated_exit(CheckMode::Bfs, *keep_call_stack, cause.raised())
                    .unwrap_or(1),
                "error",
                message.clone(),
            )
        }
        Verdict::Assumption { message } => (10, "error", message.clone()),
        Verdict::SpecError { message, .. } => (255, "error", message.clone()),
        Verdict::InvariantError { at, message, .. } => {
            use warpspec_abi::check_order::{CheckMode, later_invariant_error_exit};
            use warpspec_interp::InvariantErrorAt;
            let code = match at {
                InvariantErrorAt::Initial(_) => 75,
                InvariantErrorAt::Successor(replay) => {
                    later_invariant_error_exit(CheckMode::Bfs, None, *replay).unwrap_or(1)
                }
            };
            (code, "error", message.clone())
        }
        Verdict::InitError {
            at: warpspec_interp::InitStep::Incomplete | warpspec_interp::InitStep::Unprintable,
            message,
        } => (255, "error", message.clone()),
        Verdict::InitTemporalError {
            undefined: true,
            message,
            ..
        } => (151, "error", message.clone()),
        Verdict::InitError { message, .. } | Verdict::InitPropertyError { message, .. } => {
            (75, "error", message.clone())
        }
        Verdict::InitTemporalError { message, .. } => (255, "error", message.clone()),
        Verdict::TemporalError { .. } => (255, "error", format!("{v:?}")),
        Verdict::LivenessError { raised, .. } => (
            if *raised == warpspec_abi::RaisedKind::Assert {
                14
            } else {
                255
            },
            "error",
            format!("{v:?}"),
        ),
        Verdict::Continued(_) => (1, "stopped", format!("{v:?}")),
    }
}

pub fn show(
    run: Result<Answer, Stop>,
    json_output: bool,
    no_trace: bool,
    startup_prints: Vec<Vec<String>>,
) -> ExitCode {
    let a = match run {
        Ok(a) => a,
        Err(stop) => {
            use warpspec_abi::stop::StopKind;
            let msg = stop.message().to_owned();
            let (kind, reason, prints) = match stop {
                Stop::UnsupportedAfterStartup { startup, .. } => {
                    (StopKind::Runner, "unsupported", startup)
                }
                Stop::Unsupported(_) => (StopKind::Runner, "unsupported", vec![]),
                Stop::Spec(_) => (StopKind::Spec, "spec", vec![]),
                Stop::Config(_) => (StopKind::Config, "config", vec![]),
                Stop::TableFull(p) => (StopKind::Capacity, "table_full", p.prints),
                Stop::Memory(_) | Stop::Limit(_) => (StopKind::Capacity, "limit", vec![]),
                Stop::MaybeEval(_) => (StopKind::Runner, "unsettled", vec![]),
            };
            let prints = if prints.is_empty() {
                startup_prints
            } else {
                prints
            };
            if json_output {
                println!(
                    "{}",
                    json!({"result":"stopped","exit_code":kind.exit_code(),"error":{"kind":kind.as_wire(),"reason":reason,"message":msg},"prints":lines(&prints)})
                )
            } else {
                for p in prints {
                    println!("{}", warpspec_interp::print_text(&p))
                }
                eprintln!("{reason}: {msg}")
            }
            return ExitCode::from(kind.exit_code());
        }
    };
    let (mut code, mut verdict, mut message) = outcome(&a.verdict);
    use warpspec_abi::finalization::Disposition;
    let stop = |reason: String| {
        show(
            Err(Stop::Unsupported(reason)),
            json_output,
            no_trace,
            startup_prints,
        )
    };
    if code == 1 {
        return stop(message);
    }
    match &a.post {
        Postconditions::None | Postconditions::NotRun => {}
        Postconditions::OverIncompleteInit => {
            return stop("postcondition over incomplete Init".into());
        }
        Postconditions::Unresolved {
            name, disposition, ..
        } => {
            code = match disposition {
                Disposition::Swallow => code,
                Disposition::Exit1 => return stop(format!("unresolved postcondition {name}")),
                Disposition::Exit151 => 151,
                Disposition::Exit255 => 255,
            };
            if *disposition != Disposition::Swallow {
                verdict = "error";
                message = format!("Unresolved postcondition {name}");
            }
        }
        Postconditions::Ran { outcomes } => {
            for p in outcomes {
                match &p.held {
                    PostconditionHeld::True => continue,
                    PostconditionHeld::Refused(why) => return stop(why.clone()),
                    PostconditionHeld::Failed { message: why, .. } => return stop(why.clone()),
                    PostconditionHeld::False => {
                        if code == 0 {
                            code = 10;
                            verdict = "error";
                        }
                        message
                            .push_str(&format!("\nPostcondition {} at {} is false.", p.name, p.at));
                        break;
                    }
                }
            }
        }
    }
    if json_output {
        let mut out = json!({"tool":"warpspec","result":verdict,"exit_code":code,"cpu_backend":a.backend,"decline":a.decline,"prints":lines(&a.prints),"message":message});
        if let Some(s) = a.stats {
            out["stats"] = json!({"generated":s.generated,"distinct":s.distinct,"depth":s.depth});
        }
        if !no_trace && let Some(t) = a.trace {
            out["trace"] = t.json["trace"].clone()
        }
        if let Verdict::LivenessViolated { property, lasso } = &a.verdict {
            if !no_trace {
                out["lasso_trace"] = lasso.json.clone()
            }
            out["violation"] = json!({"kind":"temporal","property":property})
        }
        if let Verdict::PropertyViolated { kind, property } = &a.verdict {
            out["violation"] = json!({"kind":kind.name(),"property":property})
        }
        if verdict == "error" {
            let message = match &a.verdict {
                Verdict::NextError { action, .. } => format!(
                    "Error: Evaluating Next failed computing a successor{}.",
                    action
                        .as_ref()
                        .map(|s| format!(" with action {s}"))
                        .unwrap_or_default()
                ),
                _ => message.clone(),
            };
            out["error"] = json!({"kind":if matches!(a.verdict,Verdict::Assumption{..}){"assumption"}else{"evaluation"},"message":message})
        }
        if let Verdict::Violated { invariant } = a.verdict {
            out["violation"] = json!({"property":invariant})
        }
        println!("{out}");
    } else {
        for p in a.prints {
            println!("{}", warpspec_interp::print_text(&p))
        }
        println!("{message}");
        if !no_trace && let Verdict::LivenessViolated { lasso, .. } = &a.verdict {
            println!("{}", lasso.text)
        }
        if !no_trace && let Some(t) = a.trace {
            println!("{}", t.text)
        }
        if let Some(s) = a.stats {
            println!(
                "{} states generated, {} distinct states found, {} states left on queue.",
                s.generated, s.distinct, s.queue
            )
        }
    }
    ExitCode::from(code)
}

fn lines(prints: &[Vec<String>]) -> Vec<String> {
    prints
        .iter()
        .flat_map(|p| {
            warpspec_interp::print_text(p)
                .lines()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_abi::{RaisedKind, check_order::KeepCallStack};
    use warpspec_interp::{
        DisplayRow, InitStep, InitTotals, InvariantErrorAt, Lasso, NextCause, ShownState,
        TableauError,
    };

    #[test]
    fn error_exits_follow_the_replay_schedule() {
        for (stack, next, action) in [
            (KeepCallStack::Kept, 75, 75),
            (KeepCallStack::Cleared, 255, 13),
        ] {
            assert_eq!(
                outcome(&Verdict::NextError {
                    action: None,
                    message: "bad".into(),
                    cause: NextCause::Eval,
                    keep_call_stack: stack,
                    then_deadlocked: false
                })
                .0,
                next
            );
            assert_eq!(
                outcome(&Verdict::ActionPropertyError {
                    property: "P".into(),
                    message: "bad".into(),
                    cause: NextCause::Eval,
                    keep_call_stack: stack
                })
                .0,
                action
            );
        }
        assert_eq!(
            outcome(&Verdict::SpecError {
                message: "bad".into()
            })
            .0,
            255
        );
        assert_eq!(
            outcome(&Verdict::TemporalError {
                property: "P".into(),
                failure: TableauError::ActionForm
            })
            .0,
            255
        );
        for (raised, code) in [(RaisedKind::Assert, 14), (RaisedKind::Core, 255)] {
            assert_eq!(
                outcome(&Verdict::LivenessError {
                    atom: "P".into(),
                    raised
                })
                .0,
                code
            );
        }
        for (undefined, code) in [(true, 151), (false, 255)] {
            let v = Verdict::InitTemporalError {
                atom: "P".into(),
                message: "bad".into(),
                undefined,
                reported: None,
                totals: InitTotals::Replayed(7),
            };
            assert_eq!(outcome(&v).0, code);
            assert_eq!(closing_stats(&v, Stats::default()).unwrap().generated, 7);
        }
    }

    #[test]
    fn initial_totals_are_only_published_when_known() {
        let stats = Stats {
            generated: 2,
            distinct: 1,
            ..Default::default()
        };
        for at in [
            InitStep::Incomplete,
            InitStep::Unprintable,
            InitStep::State(InitTotals::Unknown),
        ] {
            assert_eq!(
                closing_stats(
                    &Verdict::InitError {
                        at,
                        message: "bad".into()
                    },
                    stats.clone()
                ),
                None
            );
        }
        let totals = InitTotals::Replayed(5);
        for verdict in [
            Verdict::InitError {
                at: InitStep::State(totals),
                message: "bad".into(),
            },
            Verdict::InvariantError {
                at: InvariantErrorAt::Initial(totals),
                invariant: "Inv".into(),
                message: "bad".into(),
            },
            Verdict::InitPropertyError {
                totals,
                atom: "P".into(),
                message: "bad".into(),
            },
        ] {
            let s = closing_stats(&verdict, stats.clone()).unwrap();
            assert_eq!((s.generated, s.distinct), (5, 1));
        }
    }

    #[test]
    fn initial_violation_omits_closing_totals() {
        let init_stats = Stats {
            generated: 4,
            distinct: 4,
            ..Default::default()
        };
        let next_stats = Stats {
            init: Some(warpspec_interp::InitCount {
                generated: 1,
                distinct: 1,
            }),
            ..init_stats.clone()
        };
        for verdict in [
            Verdict::Violated {
                invariant: "Inv".into(),
            },
            Verdict::PropertyViolated {
                kind: PropertyKind::Initial,
                property: "P".into(),
            },
        ] {
            assert_eq!(closing_stats(&verdict, init_stats.clone()), None);
            assert_eq!(
                closing_stats(&verdict, next_stats.clone()),
                Some(next_stats.clone())
            );
        }
    }

    #[test]
    fn alias_covers_the_cycle_and_only_the_recovered_prefix() {
        let row = |n: u32| DisplayRow {
            shown: ShownState {
                text: format!("count = {n}"),
                vars: json!({"count":n}),
                tla: json!({"count":n.to_string()}),
            },
        };
        let mut v = Verdict::LivenessViolated {
            property: "Live".into(),
            lasso: Lasso {
                stem: 1,
                cycle: 1,
                text: "raw".into(),
                json: json!({"stem":[{}],"cycle":[{}],"back_to":{"state":2,"action":"Stuttering"}}),
            },
        };
        apply_alias(&mut v, None, vec![row(3), row(4)]);
        let Verdict::LivenessViolated { lasso, .. } = v else {
            panic!()
        };
        assert_eq!(lasso.json["stem"][0]["vars"], json!({"count":3}));
        assert_eq!(lasso.json["cycle"][0]["vars"], json!({"count":4}));
        assert_eq!(lasso.text, "count = 3\ncount = 4\nState 3: Stuttering");
        let mut trace = Trace {
            recovery: None,
            text: "raw".into(),
            json: json!({"trace":[{},{"vars":{"x":2}}]}),
        };
        apply_alias(&mut Verdict::Deadlock, Some(&mut trace), vec![row(1)]);
        assert_eq!(
            trace.json["trace"],
            json!([{"vars":{"count":1},"tla":{"count":"1"}}])
        );
    }
}
