//! Publish a result only after the interpreter finishes all checks
use super::{Output, lines, stop};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::finalization::OutputEvent;
use warpspec_abi::finalization::{CheckKind, Disposition, FinalizerField};
use warpspec_abi::trace_recovery::{InvariantSite, TraceFailure};
use warpspec_interp::{
    CheckMessages, FinalReport, PostconditionHeld, PostconditionOutcome, Postconditions,
    PropertyKind, StartupReport, Stats, Stop, Trace, Verdict,
};
use warpspec_value::TlcError;

pub(crate) enum Answer {
    Settled(Box<StartupReport>),
    Finished(Box<FinalReport>),
}

pub(super) fn number_too_big(
    output: &Output,
    site: warpspec_interp::NumeralSite,
    numeral: &str,
    message: &str,
    startup: &[Vec<String>],
) -> ExitCode {
    use warpspec_interp::NumeralSite;
    if let Some(tlc) = &output.tlc {
        return tlc.number_too_big(site, message);
    }
    let site = match site {
        NumeralSite::Spec => "spec",
        NumeralSite::Cfg => "cfg",
    };
    if output.json {
        let mut out = output.envelope("error", 255, startup);
        out["error"] = json!({"kind":"number_too_big","invariant":null,"message":message,"hint":null,"numeral":numeral,"site":site});
        println!("{out}");
    } else {
        eprintln!("Error: {message}");
    }
    ExitCode::from(255)
}

impl Answer {
    pub(crate) fn finished(mut result: FinalReport) -> Self {
        let r = &mut result.report;
        if let Some(aliased) = result.finalized.alias.as_mut() {
            // the rows move into the trace, and the name stays for the report
            apply_alias(
                &mut r.verdict,
                r.trace.as_mut(),
                std::mem::take(&mut aliased.rows),
            );
        }
        Self::Finished(Box::new(result))
    }

    /// The cfg's ALIAS when the printed trace went through it
    fn alias(&self) -> Option<&str> {
        match self {
            Self::Settled(_) => None,
            Self::Finished(r) => r.finalized.alias.as_ref().map(|a| a.name.as_str()),
        }
    }

    pub(crate) fn verdict(&self) -> &Verdict {
        match self {
            Self::Settled(r) => &r.verdict,
            Self::Finished(r) => &r.report.verdict,
        }
    }

    pub(crate) fn events(&self) -> &[OutputEvent<Vec<String>>] {
        match self {
            Self::Settled(_) => &[],
            Self::Finished(r) => r.finalized.transcript.events(),
        }
    }

    pub(crate) fn post(&self) -> &Postconditions {
        match self {
            Self::Settled(_) => &Postconditions::NotRun,
            Self::Finished(r) => &r.finalized.postconditions,
        }
    }

    pub(crate) fn checks(&self) -> &[PostconditionOutcome] {
        match self.post() {
            Postconditions::Ran { outcomes } => outcomes,
            _ => &[],
        }
    }

    pub(crate) fn prints(&self) -> impl Iterator<Item = &Vec<String>> {
        let before = match self {
            Self::Settled(r) => &r.prints,
            Self::Finished(r) => &r.report.prints,
        };
        before
            .iter()
            .chain(self.events().iter().filter_map(printed))
            .chain(match self {
                Self::Settled(_) => [].iter(),
                Self::Finished(r) => r.report.liveness_prints.iter(),
            })
    }
}

fn printed(event: &OutputEvent<Vec<String>>) -> Option<&Vec<String>> {
    if let OutputEvent::Print(values) = event {
        Some(values)
    } else {
        None
    }
}

pub(crate) struct Resolved<'a> {
    pub(crate) answer: &'a Answer,
    pub(crate) code: u8,
    pub(crate) message: String,
    pub(crate) stats: Option<Stats>,
    pub(crate) warnings: Vec<String>,
    result: AnswerKind,
    disposition: Publication<'a>,
}

#[derive(Debug, PartialEq, Eq)]
enum AnswerKind {
    Passed,
    Violation,
    Deadlock,
    Error,
}

impl AnswerKind {
    fn as_wire(&self) -> &'static str {
        match self {
            Self::Passed => "ok",
            Self::Violation => "violation",
            Self::Deadlock => "deadlock",
            Self::Error => "error",
        }
    }
}

enum Publication<'a> {
    Primary,
    Postcondition(&'a PostconditionOutcome),
    Resolution(String),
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
        } else if let Some(action) = lasso.back_action() {
            text.push_str(&format!("\nBack to state {}: <{action}>", lasso.stem + 1));
        }
        lasso.text = text;
    } else if let Some(t) = trace {
        replace(&mut t.json["trace"]);
        t.text = text;
    }
}
/// What a verdict gives the report: an answer TLC's exit is known for, or a stop with no
/// answer where it is not
#[derive(Debug, PartialEq, Eq)]
enum VerdictOutcome {
    Answered {
        code: u8,
        result: AnswerKind,
        message: String,
    },
    /// Why the verdict cannot be published
    Stopped(String),
}

impl VerdictOutcome {
    fn answered(code: u8, result: AnswerKind, message: impl Into<String>) -> Self {
        Self::Answered {
            code,
            result,
            message: message.into(),
        }
    }

    /// An error with the exit TLC gives it, or a stop where that exit is unknown
    fn error(code: Option<u8>, message: String) -> Self {
        match code {
            Some(code) => Self::answered(code, AnswerKind::Error, message),
            None => Self::Stopped(message),
        }
    }
}

fn outcome(v: &Verdict) -> VerdictOutcome {
    use VerdictOutcome as O;
    match v {
        Verdict::NoNextAction => O::answered(
            75,
            AnswerKind::Error,
            "No next state actions defined to generate successor states from.",
        ),
        Verdict::Passed => O::answered(0, AnswerKind::Passed, "No error has been found."),
        Verdict::Violated { invariant } => O::answered(
            12,
            AnswerKind::Violation,
            format!("Invariant {invariant} is violated."),
        ),
        Verdict::Deadlock => O::answered(11, AnswerKind::Deadlock, "Deadlock reached."),
        Verdict::PropertyViolated { kind, property } => O::answered(
            if *kind == PropertyKind::SafetyTemporal {
                12
            } else {
                13
            },
            AnswerKind::Violation,
            property.clone(),
        ),
        Verdict::LivenessViolated { property, .. } => {
            O::answered(13, AnswerKind::Violation, property.clone())
        }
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
            O::error(
                site.repeated_exit(CheckMode::Bfs, *keep_call_stack, cause.raised()),
                message.to_string(),
            )
        }
        Verdict::Assumption { message, .. } => {
            O::answered(10, AnswerKind::Error, message.to_string())
        }
        Verdict::SpecError { message, .. } => {
            O::answered(255, AnswerKind::Error, message.to_string())
        }
        Verdict::InvariantError { at, message, .. } => {
            use warpspec_abi::check_order::{CheckMode, later_invariant_error_exit};
            use warpspec_interp::InvariantErrorAt;
            let code = match at {
                InvariantErrorAt::Initial(_) => Some(75),
                InvariantErrorAt::Successor(replay) => {
                    later_invariant_error_exit(CheckMode::Bfs, None, *replay)
                }
            };
            O::error(code, message.to_string())
        }
        Verdict::InitError {
            at: warpspec_interp::InitStep::Incomplete | warpspec_interp::InitStep::Unprintable,
            message,
        } => O::answered(255, AnswerKind::Error, message.to_string()),
        Verdict::InitTemporalError { error, .. } => O::answered(
            if matches!(error, TlcError::Undefined(_)) {
                151
            } else {
                255
            },
            AnswerKind::Error,
            error.to_string(),
        ),
        Verdict::InitError { message, .. } | Verdict::InitPropertyError { message, .. } => {
            O::answered(75, AnswerKind::Error, message.to_string())
        }
        Verdict::TemporalError { failure, .. } => {
            O::answered(255, AnswerKind::Error, failure.to_string())
        }
        Verdict::LivenessError { error, .. } => O::answered(
            if matches!(error, TlcError::Assert(_)) {
                14
            } else {
                255
            },
            AnswerKind::Error,
            error.to_string(),
        ),
        Verdict::Continued(_) => O::Stopped(format!("{v:?}")),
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
        Verdict::LivenessError { atom, error, .. } => {
            e["atom"] = json!(atom);
            if matches!(error, TlcError::Assert(_)) {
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

fn resolution(name: &str, failure: warpspec_abi::finalization::ResolutionFailure) -> String {
    let (before, after) = failure.message_parts(FinalizerField::Postcondition);
    format!("{before}{name}{after}")
}

fn check_name(kind: CheckKind) -> &'static str {
    match kind {
        CheckKind::Possible => "possible",
        CheckKind::Postcondition => "postcondition",
    }
}

impl Answer {
    fn resolve(&self) -> Result<Resolved<'_>, String> {
        let (mut code, mut result, message) = match outcome(self.verdict()) {
            VerdictOutcome::Answered {
                code,
                result,
                message,
            } => (code, result, message),
            VerdictOutcome::Stopped(why) => return Err(why),
        };
        let mut disposition = Publication::Primary;
        match self.post() {
            Postconditions::NotRun | Postconditions::None => {}
            Postconditions::OverIncompleteInit => {
                return Err("postcondition over incomplete Init".into());
            }
            Postconditions::Unresolved {
                name,
                failure,
                disposition: action,
            } => match action {
                Disposition::Swallow => {}
                Disposition::Exit1 => return Err(resolution(name, *failure)),
                Disposition::Exit151 | Disposition::Exit255 => {
                    code = if *action == Disposition::Exit151 {
                        151
                    } else {
                        255
                    };
                    result = AnswerKind::Error;
                    disposition = Publication::Resolution(resolution(name, *failure));
                }
            },
            Postconditions::Ran { outcomes } => {
                if let Some(check) = outcomes.last() {
                    match &check.held {
                        PostconditionHeld::Refused(why) => return Err(why.clone()),
                        PostconditionHeld::False | PostconditionHeld::Failed { .. }
                            if matches!(self.verdict(), Verdict::Passed) =>
                        {
                            code = 10;
                            result = AnswerKind::Violation;
                            disposition = Publication::Postcondition(check);
                        }
                        PostconditionHeld::True
                        | PostconditionHeld::False
                        | PostconditionHeld::Failed { .. } => {}
                    }
                }
            }
        }
        let (stats, messages) = match self {
            Answer::Settled(r) => (None, &r.messages),
            Answer::Finished(r) => (
                closing_stats(
                    self.verdict(),
                    r.report.trace.as_ref().and_then(Trace::failure),
                    r.report.stats.clone(),
                ),
                &r.report.messages,
            ),
        };
        Ok(Resolved {
            answer: self,
            code,
            result,
            message,
            disposition,
            stats,
            warnings: warnings(messages),
        })
    }

    fn post_json(&self) -> Option<Value> {
        let error = match self.post() {
            Postconditions::NotRun | Postconditions::None => return None,
            Postconditions::Unresolved { name, failure, .. } => Some(resolution(name, *failure)),
            Postconditions::OverIncompleteInit => {
                Some("postcondition over incomplete Init".to_owned())
            }
            Postconditions::Ran { .. } => self.post().refusal().map(str::to_owned),
        };
        let checked: Vec<_> = self.checks().iter().map(|p| {
            let (held, detail) = match &p.held {
                PostconditionHeld::True => ("true", None),
                PostconditionHeld::False => ("false", None),
                PostconditionHeld::Failed {message,..} => ("failed", Some(message.to_string())),
                PostconditionHeld::Refused(why) => ("refused", Some(why.clone())),
            };
            json!({"name":p.name,"location":p.at,"kind":check_name(p.kind),"outcome":held,"message":detail})
        }).collect();
        let prints = self
            .events()
            .iter()
            .skip_while(|e| !matches!(e, OutputEvent::Checking))
            .filter_map(printed);
        Some(json!({"checked":checked,"printed":lines(prints),"error":error}))
    }

    pub(super) fn settle(
        mut self,
        output: &Output,
        startup: Vec<Vec<String>>,
        effects: &super::CheckEffects,
    ) -> ExitCode {
        let writes = match &mut self {
            Self::Settled(_) => None,
            Self::Finished(r) => Some(std::mem::take(&mut r.report.pending_writes)),
        };
        let resolved = match self.resolve() {
            Ok(a) => a,
            Err(why) => {
                return stop::show(
                    output,
                    Stop::Unsupported(why),
                    startup,
                    if output.json { self.post_json() } else { None },
                );
            }
        };
        let transcript = match output
            .tlc
            .as_ref()
            .map(|tlc| tlc.prepare(&resolved))
            .transpose()
        {
            Ok(transcript) => transcript,
            Err(error) => return stop::fault(output, error, &startup),
        };
        if let Some(writes) = writes
            && let Err(error) = effects.commit(writes)
        {
            return stop::fault(
                output,
                format!("cannot commit the check's writes: {error}"),
                &startup,
            );
        }
        if let Some(emit) = transcript {
            return emit();
        }
        if output.json {
            println!("{}", resolved.json(output));
        } else {
            resolved.text(output);
        }
        ExitCode::from(resolved.code)
    }
}

impl Resolved<'_> {
    pub(crate) fn resolution_error(&self) -> Option<&str> {
        if let Publication::Resolution(why) = &self.disposition {
            Some(why)
        } else {
            None
        }
    }

    fn json(&self, output: &Output) -> Value {
        let a = self.answer;
        let mut out = output.envelope(self.result.as_wire(), self.code, a.prints());
        if let Answer::Finished(r) = a
            && let Some(sym) = &r.report.under_symmetry
        {
            out["symmetry_liveness"] =
                json!({"mode":"unreduced", "sound":true, "tableau_properties":sym.tableau});
        }
        out["cache"] = output.cache_entry();
        let setup = match a {
            Answer::Settled(r) => &r.notes,
            Answer::Finished(r) => &r.report.notes,
        };
        out["notes"].as_array_mut().unwrap().extend(
            setup
                .iter()
                .chain(&self.warnings)
                .cloned()
                .map(Value::String),
        );
        if let Some(post) = a.post_json() {
            out["postcondition"] = post;
        }
        if let Some(name) = a.alias() {
            // the interpreter shows every printed state through the ALIAS, with TLC's
            // `_ALIASEvalError` where its evaluation failed, or refuses the check, so no
            // state prints unaliased and there is nothing to warn of
            out["alias"] = json!({"name":name,"error":null,"warnings":[]});
        }
        if let Some(s) = &self.stats {
            out["stats"] = stats(s);
            out["timings"]["search_s"] = json!(s.seconds);
        }
        match &self.disposition {
            Publication::Resolution(why) => {
                out["error"] =
                    json!({"kind":"spec_evaluation","message":why,"invariant":null,"hint":null});
            }
            Publication::Postcondition(check) => {
                out["violation"] = json!({"kind":check_name(check.kind),"property":check.name});
            }
            Publication::Primary => {}
        }
        let v = a.verdict();
        if !matches!(self.disposition, Publication::Postcondition(_)) {
            if self.result == AnswerKind::Error && matches!(self.disposition, Publication::Primary)
            {
                out["error"] = error(v, &self.message);
            }
            if let Verdict::Violated { invariant } = v {
                out["violation"] = json!({"property":invariant});
            }
            if let Verdict::PropertyViolated { kind, property } = v {
                out["violation"] = json!({"kind":kind.name(),"property":property});
            }
            if let Verdict::LivenessViolated { property, lasso } = v {
                out["violation"] = json!({"kind":"temporal","property":property,"lasso":{"stem":lasso.stem,"cycle":lasso.cycle}});
                if !output.no_trace {
                    out["lasso_trace"] = lasso.json.clone();
                }
            }
        }
        if !output.no_trace
            && let Answer::Finished(r) = a
            && let Some(t) = &r.report.trace
        {
            out["trace"] = t.json["trace"].clone();
        }
        out
    }

    fn text(&self, output: &Output) {
        let a = self.answer;
        output.emit_fallback_note();
        for p in a.prints() {
            println!("{}", warpspec_interp::print_text(p));
        }
        if matches!(self.disposition, Publication::Primary)
            || !matches!(a.verdict(), Verdict::Passed)
        {
            println!("{}", self.message);
        }
        if !output.no_trace
            && let Answer::Finished(r) = a
        {
            if let Verdict::LivenessViolated { lasso, .. } = a.verdict() {
                println!("{}", lasso.text);
            }
            if let Some(t) = &r.report.trace {
                println!("{}", t.text);
            }
        }
        if let Some(why) = self.resolution_error() {
            println!("{why}");
        }
        for p in a.checks() {
            match &p.held {
                PostconditionHeld::True | PostconditionHeld::Refused(_) => {}
                PostconditionHeld::False => {
                    println!("Postcondition {} at {} is false.", p.name, p.at)
                }
                PostconditionHeld::Failed { message, .. } => println!(
                    "Evaluating postcondition {} at {} failed.\n{message}",
                    p.name, p.at
                ),
            }
        }
        if let Some(s) = &self.stats {
            println!(
                "{} states generated, {} distinct states found, {} states left on queue.",
                s.generated, s.distinct, s.queue
            );
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_abi::check_order::KeepCallStack;
    use warpspec_interp::CheckError;
    use warpspec_interp::{
        DisplayRow, InitStep, InitTotals, InvariantErrorAt, Lasso, NextCause, ShownState,
        TableauError,
    };

    /// The exit a verdict answers with, which every verdict here has
    fn exit(v: &Verdict) -> u8 {
        match outcome(v) {
            VerdictOutcome::Answered { code, .. } => code,
            VerdictOutcome::Stopped(why) => panic!("stopped: {why}"),
        }
    }

    #[test]
    fn error_exits_follow_the_replay_schedule() {
        for (stack, next, action) in [
            (KeepCallStack::Kept, 75, 75),
            (KeepCallStack::Cleared, 255, 13),
        ] {
            assert_eq!(
                exit(&Verdict::NextError {
                    action: None,
                    message: CheckError::Raised(TlcError::Eval("bad".into())),
                    cause: NextCause::Eval,
                    keep_call_stack: stack,
                    then_deadlocked: false
                }),
                next
            );
            assert_eq!(
                exit(&Verdict::ActionPropertyError {
                    property: "P".into(),
                    message: CheckError::Raised(TlcError::Eval("bad".into())),
                    cause: NextCause::Eval,
                    keep_call_stack: stack
                }),
                action
            );
        }
        assert_eq!(
            exit(&Verdict::SpecError {
                message: "bad".into()
            }),
            255
        );
        assert_eq!(
            exit(&Verdict::TemporalError {
                property: "P".into(),
                failure: TableauError::ActionForm
            }),
            255
        );
        for (error, code) in [
            (TlcError::Assert("assert".into()), 14),
            (TlcError::Eval("eval".into()), 255),
        ] {
            assert_eq!(
                exit(&Verdict::LivenessError {
                    atom: "P".into(),
                    error,
                    stacked: true
                }),
                code
            );
        }
        for (error, code) in [
            (TlcError::Undefined("bad".into()), 151),
            (TlcError::Eval("bad".into()), 255),
        ] {
            let v = Verdict::InitTemporalError {
                atom: "P".into(),
                error,
                reported: None,
                totals: InitTotals::Replayed(7),
            };
            assert_eq!(exit(&v), code);
            assert_eq!(
                closing_stats(&v, None, Stats::default()).unwrap().generated,
                7
            );
        }
    }

    #[test]
    fn a_verdict_without_a_known_exit_stops_with_no_answer() {
        use warpspec_abi::check_order::ReplayCheck;
        // an undefined name TLC's replay raised has no exit any run has shown
        let unknown = Verdict::InvariantError {
            at: InvariantErrorAt::Successor(warpspec_interp::Replay::Raised {
                check: ReplayCheck::Invariant,
                kind: None,
            }),
            invariant: "Inv".into(),
            message: CheckError::Raised(TlcError::Eval("bad".into())),
        };
        assert_eq!(outcome(&unknown), VerdictOutcome::Stopped("bad".into()));
        assert!(matches!(
            outcome(&Verdict::Continued(Vec::new())),
            VerdictOutcome::Stopped(_)
        ));
        assert_eq!(
            outcome(&Verdict::Deadlock),
            VerdictOutcome::answered(11, AnswerKind::Deadlock, "Deadlock reached.")
        );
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
                        message: CheckError::Raised(TlcError::Eval("bad".into()))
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
                message: CheckError::Raised(TlcError::Eval("bad".into())),
            },
            Verdict::InvariantError {
                at: InvariantErrorAt::Initial(totals),
                invariant: "Inv".into(),
                message: CheckError::Raised(TlcError::Eval("bad".into())),
            },
            Verdict::InitPropertyError {
                totals,
                atom: "P".into(),
                message: CheckError::Raised(TlcError::Eval("bad".into())),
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
