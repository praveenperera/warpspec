//! Publish a result only after the interpreter finishes all checks
use serde_json::json;
use std::process::ExitCode;
use warpspec_abi::finalization::OutputEvent;
use warpspec_interp::{
    FinalReport, NextCause, PostconditionHeld, Postconditions, PropertyKind, StartupReport, Stats,
    Stop, Trace, Verdict,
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
        if let (Some(t), Some(rows)) = (&mut r.trace, result.finalized.alias) {
            t.text = rows
                .iter()
                .map(|r| r.shown.text.as_str())
                .collect::<Vec<_>>()
                .join("\n");
            if let Some(states) = t.json["trace"].as_array_mut() {
                for (s, row) in states.iter_mut().zip(rows) {
                    s["vars"] = row.shown.vars;
                    s["tla"] = row.shown.tla
                }
            }
        }
        Self {
            verdict: r.verdict,
            stats: Some(r.stats),
            trace: r.trace,
            prints: r.prints,
            backend,
            decline,
            post: result.finalized.postconditions,
        }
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
        Verdict::NextError { cause, message, .. }
        | Verdict::ActionPropertyError { cause, message, .. } => {
            let code = match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => 14,
                NextCause::Module
                | NextCause::Composed
                | NextCause::Overflow
                | NextCause::ConstraintModule(_)
                | NextCause::ConstraintOverflow(_) => 255,
                NextCause::Eval
                | NextCause::Incomplete
                | NextCause::ConstraintNotBoolean(_)
                | NextCause::ConstraintEval(_) => 75,
            };
            (code, "error", message.clone())
        }
        Verdict::Assumption { message } => (10, "error", message.clone()),
        Verdict::SpecError { message, .. } => (150, "error", message.clone()),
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
        Verdict::InitError { message, .. }
        | Verdict::InitPropertyError { message, .. }
        | Verdict::InitTemporalError { message, .. } => (75, "error", message.clone()),
        Verdict::TemporalError { .. } | Verdict::LivenessError { .. } | Verdict::Continued(_) => {
            (1, "stopped", format!("{v:?}"))
        }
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
