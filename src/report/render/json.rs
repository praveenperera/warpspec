//! The report `docs/schema/check-v1.json` describes
use super::{Finished, PAUSED, Render, UNREAD, Unread, lines};
use crate::report::answer::{Answer, AnswerKind, CheckTrace, Publication, resolution};
use crate::report::totals::{self, Search};
use crate::report::transcript::StopTranscript;
use crate::report::{Output, TraceDisplay, continued, draft, simulate};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::finalization::CheckKind;
use warpspec_abi::trace_recovery::{RecoveryFailureKind, RecoveryPhase, TraceRecoveryOutcome};
use warpspec_abi::wire::CheckpointReport;
use warpspec_interp::{
    AliasedTrace, DisplayKind, InitReported, PostconditionHeld, Postconditions, PrintPhase,
    PropertyKind, RowFault, Trace, Verdict,
};
use warpspec_value::TlcError;

pub(in crate::report) struct Json<'o>(pub(in crate::report) &'o Output);

impl Render for Json<'_> {
    fn answer(&self, finished: &Finished<'_>) -> ExitCode {
        println!("{}", answer(self.0, finished));
        ExitCode::from(finished.resolved.code)
    }

    fn stop(&self, stop: &StopTranscript<'_>) -> ExitCode {
        println!("{}", draft::close_stop(self.0, stop));
        ExitCode::from(stop.stop.tag.kind().exit_code())
    }

    fn paused(&self, saved: &CheckpointReport, prints: &[Vec<String>]) -> ExitCode {
        println!("{}", draft::paused(self.0, saved, PAUSED, prints));
        ExitCode::from(PAUSED)
    }

    fn unread(&self, what: Unread<'_>, message: &str, startup: &[Vec<String>]) -> ExitCode {
        println!("{}", draft::unread(self.0, UNREAD, startup, what, message));
        ExitCode::from(UNREAD)
    }
}

fn answer(output: &Output, finished: &Finished<'_>) -> Value {
    let Finished {
        resolved,
        transcript,
        display,
        diagnostics,
        evidence,
    } = finished;
    let a = resolved.answer;
    let mut out = draft::answered(
        output,
        &resolved.result,
        evidence,
        resolved.code,
        transcript.prints(),
    );
    // a spec may keep the interpreter's search in TLC's order on one worker
    if let Answer::Finished(r) = a
        && let Some(workers) = r.report.stats.workers
    {
        out["threads"] = json!(workers);
    }
    if let Answer::Finished(r) = a
        && let Some(sym) = &r.report.under_symmetry
    {
        out["symmetry_liveness"] =
            json!({"mode":"unreduced", "sound":true, "tableau_properties":sym.tableau});
    }
    if let Answer::Finished(r) = a
        && let Some(dispatch) = r.report.stats.dispatch
    {
        out["workers_ran"] = json!(dispatch.workers_ran());
        out["parallel_batches"] = json!(dispatch.parallel_batches());
    }
    if let Some(sim) = a.simulation() {
        simulate::attach(&mut out, sim);
    }
    let setup = match a {
        Answer::Settled(r) => &r.notes,
        Answer::Finished(r) => &r.report.notes,
    };
    out["notes"].as_array_mut().unwrap().extend(
        setup
            .iter()
            .chain(&resolved.warnings)
            .cloned()
            .map(Value::String),
    );
    if let Some(post) = checks(a.post(), transcript.prints_in(PrintPhase::Checks)) {
        out["postcondition"] = post;
    }
    let aliased = a.aliased();
    if let Some(alias) = aliased.first() {
        out["alias"] = json!({
            "name": alias.name,
            "error": alias_error(&aliased),
            "warnings": alias_warnings(&aliased),
        });
    }
    let v = a.verdict();
    if let Some(s) = &resolved.stats {
        out["timings"]["search_s"] = json!(s.seconds);
    }
    match &resolved.disposition {
        Publication::Resolution(unresolved) => {
            out["error"] = json!({
                "kind": "spec_evaluation",
                "message": unresolved.message,
                "invariant": null,
                "hint": null,
            });
        }
        Publication::Postcondition(check) => {
            out["violation"] = json!({"kind":check_name(check.kind),"property":check.name});
        }
        // the `postcondition` field says why it could not be resolved
        Publication::Primary | Publication::PrimaryThenResolution(_) => {}
    }
    if let Some(s) = &resolved.stats {
        totals::write(&mut out, output, v, s);
        if let Some(dfid) = output.dfid {
            out["stats"]["dfid"] = dfid.json(resolved, s);
        }
    }
    if let Verdict::Continued(items) = v {
        continued::json(&mut out, items, output, &resolved.message, Search::of(v));
        diagnostics.json(&mut out);
        return out;
    }
    draft::omitted(&mut out, *display);
    if output.continued.is_some() && matches!(v, Verdict::Passed) {
        out["violations"] = json!([]);
    }
    if !matches!(resolved.disposition, Publication::Postcondition(_)) {
        if resolved.result == AnswerKind::Error
            && matches!(resolved.disposition, Publication::Primary)
        {
            out["error"] = error(v, &resolved.message);
        }
        match v {
            Verdict::Violated { invariant } => {
                out["violation"] = json!({"property":invariant});
            }
            Verdict::PropertyViolated { kind, property } => {
                out["violation"] = json!({"kind":kind.name(),"property":property});
            }
            // TLC's second pass over Init reports a false check past the atom's error
            Verdict::InitTemporalError {
                reported: Some(check),
                ..
            } => {
                out["violation"] = match check {
                    InitReported::Invariant(name) => json!({"property":name}),
                    InitReported::Property(name) => {
                        json!({"kind":PropertyKind::Initial.name(),"property":name})
                    }
                };
            }
            Verdict::LivenessViolated { property, lasso } => {
                out["violation"] = json!({"kind":"temporal","property":property,"lasso":{"stem":lasso.stem,"cycle":lasso.cycle}});
                if *display == TraceDisplay::Shown {
                    out["lasso_trace"] = lasso.json.clone();
                }
            }
            Verdict::Passed
            | Verdict::Deadlock
            | Verdict::Continued(_)
            | Verdict::NoNextAction
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::InitError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitTemporalError { reported: None, .. }
            | Verdict::TemporalError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::ActionPropertyError { .. } => {}
        }
    }
    match a.check_trace() {
        Some(CheckTrace::Initial(state)) if *display == TraceDisplay::Shown => {
            out["trace"] =
                json!([{"state":1,"action":"Initial predicate","vars":state.vars,"tla":state.tla}]);
        }
        Some(CheckTrace::Behavior(t)) => {
            if *display == TraceDisplay::Shown {
                out["trace"] = t.json["trace"].clone();
            }
            // what TLC printed is part of the answer whether or not the trace is shown
            if let Some(met) = rebuild_error(t) {
                out["trace_rebuild"] = json!(met);
            }
        }
        Some(CheckTrace::Initial(_)) | None => {}
    }
    diagnostics.json(&mut out);
    out
}

/// What TLC met as it rebuilt `trace`'s last step, by its name in `trace_rebuild`; none where
/// it rebuilt the step, or prints another in its place and goes on
pub(in crate::report) fn rebuild_error(trace: &Trace) -> Option<&'static str> {
    let outcome = trace.recovery.as_ref()?.decided.outcome();
    let TraceRecoveryOutcome::FailedLikeTlc(failure) = outcome else {
        return None;
    };
    if failure.phase() != RecoveryPhase::FinalActionRebuild {
        return None;
    }
    match failure.kind() {
        RecoveryFailureKind::NullSuccessor => Some("null_successor"),
        RecoveryFailureKind::RecoveredNull => Some("recovered_null"),
        RecoveryFailureKind::EvalFault(raised) => Some(raised.as_wire()),
        RecoveryFailureKind::TooManyNextStates => Some("too_many_next_states"),
        RecoveryFailureKind::NoMatchingInitialState
        | RecoveryFailureKind::NoMatchingTransition
        | RecoveryFailureKind::PrunedByConstraint
        | RecoveryFailureKind::PrunedSymmetryTwin
        | RecoveryFailureKind::ActionSplitAmbiguous => None,
    }
}

/// The states shown by their variables because TLC's printer threw on what shows them, or
/// because its text is not reproduced, and why
pub(super) fn alias_error(aliased: &[&AliasedTrace]) -> Option<String> {
    let mut errors: Vec<_> = aliased.iter().filter_map(|a| trace_error(a)).collect();
    errors.dedup();
    (!errors.is_empty()).then(|| errors.join("; "))
}

fn trace_error(alias: &AliasedTrace) -> Option<String> {
    let faulty = || (alias.rows.iter().enumerate()).filter_map(|(i, row)| Some((i, row.fault()?)));
    let mut causes: Vec<&RowFault> = Vec::new();
    for (_, fault) in faulty() {
        if !causes.contains(&fault) {
            causes.push(fault);
        }
    }
    let causes = causes.into_iter().map(|cause| {
        let why = match cause {
            RowFault::Format { format, thrown } => format!(
                "the ALIAS's _format {format} makes Java throw {}: {thrown}",
                thrown.class
            ),
            RowFault::View(error) => format!("the VIEW raises an error: {error}"),
            RowFault::Unreproduced { format, why } => {
                format!("the ALIAS's _format {format} is not reproduced: {why}")
            }
        };
        let states: Vec<_> = faulty()
            .filter(|(_, fault)| *fault == cause)
            .map(|(i, _)| (i + 1).to_string())
            .collect();
        match &states[..] {
            [state] => format!("{why}; on state {state}, that state prints its variables"),
            states => format!(
                "{why}; on states {}, those states print their variables",
                states.join(", ")
            ),
        }
    });
    let causes: Vec<_> = causes.collect();
    (!causes.is_empty()).then(|| format!("ALIAS {}: {}", alias.name, causes.join("; ")))
}

/// The states whose ALIAS TLC shows as their variables
pub(super) fn alias_warnings(aliased: &[&AliasedTrace]) -> Vec<String> {
    let mut warnings: Vec<_> = aliased.iter().flat_map(|a| trace_warnings(a)).collect();
    warnings.dedup();
    warnings
}

fn trace_warnings(alias: &AliasedTrace) -> Vec<String> {
    let reasons = [
        (DisplayKind::NonRecord, "is no record"),
        (DisplayKind::EvalError, "raised an evaluation error"),
    ];
    reasons
        .into_iter()
        .filter_map(|(kind, reason)| {
            let states = alias
                .rows
                .iter()
                .enumerate()
                .filter(|(_, row)| row.kind == kind)
                .map(|(i, _)| (i + 1).to_string())
                .collect::<Vec<_>>();
            if states.is_empty() {
                return None;
            }
            let states = states.join(", ");
            Some(format!(
                "ALIAS {} {reason} on states {states}. These states show their variables.",
                alias.name
            ))
        })
        .collect()
}

fn error(v: &Verdict, message: &str) -> Value {
    use warpspec_interp::{CheckError, NextCause};
    use warpspec_trace::gen_meta::IntError;
    use warpspec_value::ArithmeticFault;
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
        Verdict::NextError {
            action,
            cause,
            message,
            ..
        } => {
            e["action"] = json!(action);
            if let CheckError::Raised(TlcError::Overflow(detail)) = message {
                e["site"] = json!("next");
                if let Some(IntError::Overflow { computing }) = IntError::parse(detail) {
                    e["computing"] = json!(computing);
                }
            }
            match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
                NextCause::Composed => "composed_evaluation",
                NextCause::Incomplete => "incomplete_successor",
                NextCause::Overflow | NextCause::ConstraintOverflow(_) => "int_overflow",
                NextCause::Module | NextCause::ConstraintModule(_)
                    if matches!(
                        message,
                        CheckError::Raised(TlcError::Arithmetic(
                            ArithmeticFault::NegativeExponent | ArithmeticFault::ZeroPower,
                            _
                        ))
                    ) =>
                {
                    e["site"] = json!("next");
                    "int_error"
                }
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

/// The `postcondition` field, none where nothing was to be checked
pub(in crate::report) fn checks<'a>(
    post: &Postconditions,
    prints: impl Iterator<Item = &'a Vec<String>>,
) -> Option<Value> {
    let error = match post {
        Postconditions::NotRun | Postconditions::None => return None,
        Postconditions::Unresolved { name, failure, .. } => Some(resolution(name, *failure)),
        Postconditions::OverIncompleteInit => Some("postcondition over incomplete Init".to_owned()),
        Postconditions::Ran { .. } => post.refusal().map(str::to_owned),
    };
    let outcomes: &[_] = match post {
        Postconditions::Ran { outcomes } => outcomes,
        Postconditions::NotRun
        | Postconditions::None
        | Postconditions::OverIncompleteInit
        | Postconditions::Unresolved { .. } => &[],
    };
    let checked: Vec<_> = outcomes.iter().map(|p| {
            let (held, detail) = match &p.held {
                PostconditionHeld::True => ("true", None),
                PostconditionHeld::False => ("false", None),
                PostconditionHeld::Failed {message,..} => ("failed", Some(message.to_string())),
                PostconditionHeld::Refused(why) => ("refused", Some(why.clone())),
            };
            json!({"name":p.name,"location":p.at,"kind":check_name(p.kind),"outcome":held,"message":detail})
        }).collect();
    Some(json!({"checked":checked,"printed":lines(prints),"error":error}))
}

fn check_name(kind: CheckKind) -> &'static str {
    match kind {
        CheckKind::TraceDump => "trace_dump",
        CheckKind::Possible => "possible",
        CheckKind::Postcondition => "postcondition",
    }
}
