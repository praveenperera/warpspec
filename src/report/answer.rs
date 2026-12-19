//! Publish a result only after the interpreter finishes all checks
use super::{Output, lines, stop};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::finalization::OutputEvent;
use warpspec_abi::finalization::{CheckKind, Disposition, FinalizerField};
use warpspec_abi::trace_recovery::{InvariantSite, TraceFailure};
use warpspec_interp::{
    CheckMessages, FinalReport, InitCount, InitDiagnostic, PostconditionHeld, Postconditions,
    PropertyKind, StartupReport, Stats, Stop, Trace, UnderSymmetry, Verdict,
};

pub struct Answer {
    verdict: Verdict,
    stats: Option<Stats>,
    trace: Option<Trace>,
    prints: Vec<Vec<String>>,
    notes: Vec<String>,
    setup: Vec<String>,
    messages: CheckMessages,
    startup_prints: usize,
    init: Option<InitCount>,
    under_symmetry: Option<UnderSymmetry>,
    post: Postconditions,
    post_prints: Vec<Vec<String>>,
    /// The cfg's ALIAS when the printed trace went through it
    alias: Option<String>,
    replay_prints: Vec<Vec<String>>,
}
impl Answer {
    pub fn settled(r: StartupReport) -> Self {
        Self {
            startup_prints: r.prints.len(),
            init: None,
            verdict: r.verdict,
            stats: None,
            trace: None,
            prints: r.prints,
            notes: warnings(&r.messages),
            setup: r.notes,
            messages: r.messages,
            under_symmetry: r.under_symmetry,
            post: Postconditions::NotRun,
            post_prints: vec![],
            alias: None,
            replay_prints: vec![],
        }
    }
    pub fn finished(result: FinalReport) -> Self {
        let mut r = result.report;
        let mut post_prints = Vec::new();
        let mut checking = false;
        for event in result.finalized.transcript.events() {
            if matches!(event, OutputEvent::Checking) {
                checking = true;
            }
            if let OutputEvent::Print(line) = event {
                if checking {
                    post_prints.push(line.clone());
                }
                r.prints.push(line.clone())
            }
        }
        let alias = result.finalized.alias.map(|aliased| {
            apply_alias(&mut r.verdict, r.trace.as_mut(), aliased.rows);
            aliased.name
        });
        Self {
            startup_prints: r.startup_prints,
            init: r.stats.init,
            stats: closing_stats(
                &r.verdict,
                r.trace.as_ref().and_then(Trace::failure),
                r.stats,
            ),
            verdict: r.verdict,
            trace: r.trace,
            prints: r.prints,
            notes: warnings(&r.messages),
            setup: r.notes,
            messages: r.messages,
            under_symmetry: r.under_symmetry,
            post: result.finalized.postconditions,
            post_prints,
            alias,
            replay_prints: match r.init_diagnostic {
                Some(
                    InitDiagnostic::Predicate { prints, .. }
                    | InitDiagnostic::Evaluation { prints, .. },
                ) => prints,
                None | Some(InitDiagnostic::Fingerprint { .. }) => r.stack_prints,
            },
        }
    }
}

fn warnings(messages: &CheckMessages) -> Vec<String> {
    crate::pcal::check_stale_files(&messages.modules)
        .into_iter()
        .map(|(_, _, message)| message)
        .collect()
}

fn closing_stats(
    verdict: &Verdict,
    failure: Option<TraceFailure>,
    mut stats: Stats,
) -> Option<Stats> {
    use warpspec_interp::{InitStep, InitTotals, InvariantErrorAt};
    let totals = match verdict {
        // TLC prints no closing totals for a violation on an initial state
        Verdict::Violated { .. }
            if failure == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
        {
            return None;
        }
        Verdict::NoNextAction
        | Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            ..
        } => return None,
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
        Verdict::NoNextAction => (
            75,
            "error",
            "No next state actions defined to generate successor states from.".into(),
        ),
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

fn stats(s: &Stats) -> Value {
    let init = s.init.unwrap_or(warpspec_interp::InitCount {
        generated: s.generated,
        distinct: s.distinct,
    });
    let rate = |n: u64| (s.seconds > 0.).then(|| n as f64 / s.seconds);
    json!({"generated":s.generated,"distinct":s.distinct,"depth":s.depth,"queue":s.queue,
        "init":init.distinct,"init_generated":init.generated,"widest_level":s.widest_level,
        "seconds":s.seconds,"distinct_per_s":rate(s.distinct),"generated_per_s":rate(s.generated)})
}

fn error(v: &Verdict, message: &str) -> Value {
    use warpspec_interp::NextCause;
    let mut e = json!({"invariant":null,"message":message,"hint":null});
    let kind = match v {
        Verdict::NoNextAction => "no_next_action",
        Verdict::Assumption { .. } => "assumption",
        Verdict::SpecError { .. } => "spec_evaluation",
        Verdict::InitError { .. } => "init_evaluation",
        Verdict::InvariantError { invariant, .. } => {
            e["invariant"] = json!(invariant);
            "evaluation"
        }
        Verdict::LivenessError { atom, raised } => {
            e["atom"] = json!(atom);
            if *raised == warpspec_abi::RaisedKind::Assert {
                "liveness_assert"
            } else {
                "liveness_evaluation"
            }
        }
        Verdict::InitTemporalError { atom, .. } => {
            e["invariant"] = json!(atom);
            "temporal_evaluation"
        }
        Verdict::TemporalError { property, .. } => {
            e["property"] = json!(property);
            "temporal_evaluation"
        }
        Verdict::InitPropertyError { atom, .. } => {
            e["property"] = json!(atom);
            "property_evaluation"
        }
        Verdict::ActionPropertyError {
            cause, property, ..
        } => {
            e["property"] = json!(property);
            if cause.raised() == warpspec_abi::RaisedKind::Assert {
                "action_property_assert"
            } else {
                "action_property_evaluation"
            }
        }
        Verdict::NextError { action, cause, .. } => {
            e["action"] = json!(action);
            match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
                NextCause::Composed => "composed_evaluation",
                NextCause::Incomplete => "incomplete_successor",
                NextCause::Overflow | NextCause::ConstraintOverflow(_) => "int_overflow",
                NextCause::Eval
                | NextCause::Module
                | NextCause::ConstraintNotBoolean(_)
                | NextCause::ConstraintEval(_)
                | NextCause::ConstraintModule(_) => "next_evaluation",
            }
        }
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::Continued(_) => unreachable!(),
    };
    e["kind"] = json!(kind);
    e
}

impl Answer {
    pub(super) fn publish(self, output: &Output, startup: Vec<Vec<String>>) -> ExitCode {
        let a = self;
        let (mut code, mut result, mut message) = outcome(&a.verdict);
        let refuse = |why, post| stop::show(output, Stop::Unsupported(why), startup, post);
        if code == 1 {
            return refuse(message, None);
        }
        let first_message = message.clone();
        let mut violation = None;
        let mut resolution_error = None;
        let mut checked = vec![];
        let mut post_failure = None;
        let mut refusal = None;
        match &a.post {
            Postconditions::NotRun | Postconditions::None => {}
            Postconditions::OverIncompleteInit => {
                refusal = Some("postcondition over incomplete Init".to_owned())
            }
            Postconditions::Unresolved {
                name,
                failure,
                disposition,
            } => {
                let (before, after) = failure.message_parts(FinalizerField::Postcondition);
                let why = format!("{before}{name}{after}");
                match disposition {
                    Disposition::Swallow => {}
                    Disposition::Exit1 => refusal = Some(why.clone()),
                    Disposition::Exit151 | Disposition::Exit255 => {
                        code = if *disposition == Disposition::Exit151 {
                            151
                        } else {
                            255
                        };
                        result = "error";
                        message = why.clone();
                    }
                }
                resolution_error = Some(why);
            }
            Postconditions::Ran { outcomes } => {
                for p in outcomes {
                    let kind = match p.kind {
                        CheckKind::Possible => "possible",
                        CheckKind::Postcondition => "postcondition",
                    };
                    let (held, detail) = match &p.held {
                        PostconditionHeld::True => ("true", None),
                        PostconditionHeld::False => ("false", None),
                        PostconditionHeld::Failed { message, .. } => ("failed", Some(message)),
                        PostconditionHeld::Refused(why) => {
                            refusal = Some(why.clone());
                            ("refused", Some(why))
                        }
                    };
                    checked.push(json!({"name":p.name,"location":p.at,"kind":kind,"outcome":held,"message":detail}));
                    if matches!(p.held, PostconditionHeld::True) {
                        continue;
                    }
                    post_failure = Some(&p.held);
                    if code == 0 {
                        code = 10;
                        result = "violation";
                        violation = Some(json!({"kind":kind,"property":p.name}));
                        message.clear();
                    } else {
                        message.push('\n');
                    }
                    if let Some(why) = detail {
                        message.push_str(&format!(
                            "Evaluating postcondition {} at {} failed.\n{why}",
                            p.name, p.at
                        ));
                    } else {
                        message
                            .push_str(&format!("Postcondition {} at {} is false.", p.name, p.at));
                    }
                    break;
                }
            }
        }
        let post = (!matches!(a.post, Postconditions::None | Postconditions::NotRun)).then(|| {
            json!({"checked":checked, "printed":lines(&a.post_prints),
                   "error":resolution_error.as_ref().or(refusal.as_ref())})
        });
        if let Some(why) = refusal {
            return refuse(why, post);
        }
        let no_trace = output.no_trace;
        if let Some(tlc) = &output.tlc {
            return tlc.answer(crate::tlc::tool::Answer {
                verdict: &a.verdict,
                stats: a.stats.as_ref(),
                trace: a.trace.as_ref(),
                replay_prints: &a.replay_prints,
                startup_prints: a.startup_prints,
                messages: &a.messages,
                init: a.init,
                notes: &a.notes,
                under_symmetry: a.under_symmetry.as_ref(),
                prints: &a.prints,
                post_prints: a.post_prints.len(),
                post_failure,
                message: &message,
                code,
            });
        }
        if output.json {
            let mut out = output.envelope(result, code, &a.prints);
            out["cache"] = output.cache_entry();
            out["notes"]
                .as_array_mut()
                .unwrap()
                .extend(a.setup.into_iter().chain(a.notes).map(Value::String));
            if let Some(post) = post {
                out["postcondition"] = post;
            }
            if let Some(name) = &a.alias {
                // the interpreter shows every printed state through the ALIAS, with TLC's
                // `_ALIASEvalError` where its evaluation failed, or refuses the check, so no
                // state prints unaliased and there is nothing to warn of
                out["alias"] = json!({"name":name,"error":null,"warnings":[]});
            }
            if let Some(s) = &a.stats {
                out["stats"] = stats(s);
                out["timings"]["search_s"] = json!(s.seconds);
            }
            if matches!(
                a.post,
                Postconditions::Unresolved {
                    disposition: Disposition::Exit151 | Disposition::Exit255,
                    ..
                }
            ) {
                out["error"] = json!({"kind":"spec_evaluation","message":message,"invariant":null,"hint":null});
            } else {
                if result == "error" {
                    out["error"] = error(&a.verdict, &first_message);
                }
                if let Some(v) = violation {
                    out["violation"] = v;
                }
                if let Verdict::Violated { invariant } = &a.verdict {
                    out["violation"] = json!({"property":invariant});
                }
                if let Verdict::PropertyViolated { kind, property } = &a.verdict {
                    out["violation"] = json!({"kind":kind.name(),"property":property});
                }
                if let Verdict::LivenessViolated { property, lasso } = &a.verdict {
                    out["violation"] = json!({"kind":"temporal","property":property,"lasso":{"stem":lasso.stem,"cycle":lasso.cycle}});
                    if !no_trace {
                        out["lasso_trace"] = lasso.json.clone();
                    }
                }
                if !no_trace && let Some(t) = a.trace {
                    out["trace"] = t.json["trace"].clone();
                }
            }
            println!("{out}");
        } else {
            output.emit_fallback_note();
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
            assert_eq!(
                closing_stats(&v, None, Stats::default()).unwrap().generated,
                7
            );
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
                    None,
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
            let s = closing_stats(&verdict, None, stats.clone()).unwrap();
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
        let inv = Verdict::Violated {
            invariant: "Inv".into(),
        };
        let initial = Some(TraceFailure::Invariant(InvariantSite::InitialState));
        assert_eq!(closing_stats(&inv, initial, init_stats.clone()), None);
        let property = Verdict::PropertyViolated {
            kind: PropertyKind::Initial,
            property: "P".into(),
        };
        assert_eq!(
            closing_stats(&property, Some(TraceFailure::InitialProperty), init_stats),
            None
        );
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
