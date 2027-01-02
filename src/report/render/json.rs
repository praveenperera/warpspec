//! The report `docs/schema/check-v1.json` describes
use super::{Finished, PAUSED, Render, UNREAD, Unread, lines};
use crate::report::answer::{Answer, AnswerKind, CheckTrace, Publication, resolution};
use crate::report::totals::{self, Search};
use crate::report::transcript::StopTranscript;
use crate::report::{Output, Paused, TraceDisplay, continued, draft, simulate};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::finalization::CheckKind;
use warpspec_abi::trace_recovery::{RecoveryFailureKind, RecoveryPhase, TraceRecoveryOutcome};
use warpspec_interp::{
    AliasedTrace, CheckError, DisplayKind, InitReported, InitStep, IntegerPolicy, NextCause,
    PostconditionHeld, Postconditions, PrintPhase, PropertyKind, RowFault, StateCheck, Trace,
    Verdict,
};
use warpspec_trace::gen_meta::IntError;
use warpspec_value::{ArithmeticFault, TlcError};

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

    fn paused(&self, paused: &Paused, startup: &[Vec<String>]) -> ExitCode {
        println!("{}", draft::paused(self.0, paused, PAUSED, startup));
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
            out["error"] = error(output.integers, v, &resolved.message);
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
    if let Some(named) = a.violated()
        && let Verdict::LivenessViolated { property, .. }
        | Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            property,
        } = v
        && out["violation"]["property"].as_str() == Some(property)
        && !(named.errors.is_empty() && named.names == [property.as_str()])
    {
        let errors: Vec<&str> = named.errors.iter().map(|e| e.message()).collect();
        out["violated_properties"] = json!({"names": named.names, "errors": errors});
    }
    if let Some(property) = a.also_violated() {
        out["also_violated"] = json!(property);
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
            if let Some(met) = t.recovery.as_ref().and_then(|r| r.unshown.as_ref()) {
                out["trace_unshown"] = json!(met.raised.as_wire());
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
            RowFault::Recursion { why } => why.clone(),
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

/// An error of TLC's 32-bit arithmetic as a reader of the report tells it from others
struct IntegerError<'a> {
    kind: &'static str,
    /// The operation TLC names, which only an overflow has
    computing: Option<&'a str>,
}

impl<'a> IntegerError<'a> {
    fn of(integers: IntegerPolicy, error: &'a CheckError) -> Option<Self> {
        match integers {
            IntegerPolicy::Math => return None,
            IntegerPolicy::Tlc32 => {}
        }
        match error {
            CheckError::Raised(TlcError::Overflow(detail)) => Some(Self {
                kind: "int_overflow",
                computing: IntError::computing(detail),
            }),
            CheckError::Raised(TlcError::Arithmetic(
                ArithmeticFault::NegativeExponent | ArithmeticFault::ZeroPower,
                _,
            )) => Some(Self {
                kind: "int_error",
                computing: None,
            }),
            CheckError::Raised(
                TlcError::Arithmetic(
                    ArithmeticFault::DivisionByZero | ArithmeticFault::InvalidModulo,
                    _,
                )
                | TlcError::Eval(_)
                | TlcError::Method(_)
                | TlcError::Sourced(_)
                | TlcError::Undefined(_)
                | TlcError::Module(_)
                | TlcError::EmptySequence(_)
                | TlcError::Assert(_),
            )
            | CheckError::NoChoice(_)
            | CheckError::NonBoolean(_)
            | CheckError::Incomplete(_)
            | CheckError::Unprintable(_) => None,
        }
    }

    /// Names where it was raised in `out`, and gives its kind
    fn at(self, site: &str, out: &mut Value) -> &'static str {
        out["site"] = json!(site);
        if let Some(computing) = self.computing {
            out["computing"] = json!(computing);
        }
        self.kind
    }
}

fn error(integers: IntegerPolicy, v: &Verdict, message: &str) -> Value {
    let mut e = json!({"invariant":null,"message":message,"hint":null});
    let raised = |error| IntegerError::of(integers, error);
    let kind = match v {
        Verdict::NoNextAction => "no_next_action",
        Verdict::Assumption { .. } => "assumption",
        Verdict::SpecError { .. } => "spec_evaluation",
        Verdict::InitError { message, at } => match at {
            InitStep::State(StateCheck::View, _) => "view_evaluation",
            InitStep::State(StateCheck::Possible, _) => "possible_evaluation",
            InitStep::Predicate
            | InitStep::Incomplete
            | InitStep::Unprintable
            | InitStep::State(StateCheck::Constraint | StateCheck::Fingerprint, _) => {
                raised(message).map_or("init_evaluation", |int| int.at("init", &mut e))
            }
        },
        Verdict::InvariantError {
            invariant, message, ..
        } => {
            e["invariant"] = json!(invariant);
            raised(message).map_or("evaluation", |int| int.at("invariant", &mut e))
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
            let kind = next_kind(*cause);
            match cause {
                NextCause::Module
                | NextCause::Overflow
                | NextCause::Composed
                | NextCause::ConstraintModule(_)
                | NextCause::ConstraintOverflow(_) => {
                    raised(message).map_or(kind, |int| int.at("next", &mut e))
                }
                NextCause::Eval
                | NextCause::Assert
                | NextCause::Incomplete
                | NextCause::ConstraintNotBoolean(_)
                | NextCause::ConstraintAssert(_)
                | NextCause::ConstraintEval(_) => kind,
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

/// The `error.kind` of an error computing or admitting a successor, by what raised it
pub(in crate::report) fn next_kind(cause: NextCause) -> &'static str {
    match cause {
        NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
        NextCause::Composed => "composed_evaluation",
        NextCause::Incomplete => "incomplete_successor",
        NextCause::Eval
        | NextCause::Module
        | NextCause::Overflow
        | NextCause::ConstraintNotBoolean(_)
        | NextCause::ConstraintEval(_)
        | NextCause::ConstraintModule(_)
        | NextCause::ConstraintOverflow(_) => "next_evaluation",
    }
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::{Invocation, SearchEvidence, render::Unread, stop};
    use std::{collections::BTreeSet, path::Path, time::Instant};
    use warpspec_abi::check_order::KeepCallStack;
    use warpspec_abi::{StopKind, wire::StopTag};
    use warpspec_interp::{InitTotals, InvariantErrorAt, NumeralSite, Pruner, TableauError};

    /// Refuses a field the schema does not list
    fn close(schema: &mut Value) {
        match schema {
            Value::Object(map) => {
                if map.contains_key("properties") {
                    map.entry("additionalProperties").or_insert(json!(false));
                }
                map.values_mut().for_each(close);
            }
            Value::Array(items) => items.iter_mut().for_each(close),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }

    fn eval(message: &str) -> CheckError {
        CheckError::Raised(TlcError::Eval(message.into()))
    }

    fn overflow() -> CheckError {
        CheckError::Raised(TlcError::Overflow(
            "Overflow when computing 2147483647+1".into(),
        ))
    }

    fn power() -> CheckError {
        CheckError::Raised(TlcError::Arithmetic(
            ArithmeticFault::ZeroPower,
            "0^0 is undefined.".into(),
        ))
    }

    fn init(at: InitStep, message: CheckError) -> Verdict {
        Verdict::InitError { message, at }
    }

    fn state(check: StateCheck) -> InitStep {
        InitStep::State(check, InitTotals::SoFar)
    }

    fn next(cause: NextCause, message: CheckError) -> Verdict {
        Verdict::NextError {
            action: Some("Step".into()),
            message,
            cause,
            keep_call_stack: KeepCallStack::Kept,
            then_deadlocked: false,
        }
    }

    fn invariant(message: CheckError) -> Verdict {
        Verdict::InvariantError {
            invariant: "Inv".into(),
            message,
            at: InvariantErrorAt::Initial(InitTotals::SoFar),
        }
    }

    fn property(cause: NextCause, message: CheckError) -> Verdict {
        Verdict::ActionPropertyError {
            property: "Prop".into(),
            message,
            cause,
            keep_call_stack: KeepCallStack::Kept,
        }
    }

    fn liveness(error: TlcError) -> Verdict {
        Verdict::LivenessError {
            atom: "Live: state predicate 0".into(),
            error,
            stacked: false,
        }
    }

    fn live_init(reported: Option<InitReported>) -> Verdict {
        Verdict::InitTemporalError {
            atom: "Live: state predicate 0".into(),
            error: TlcError::Eval("boom".into()),
            reported,
            totals: InitTotals::SoFar,
        }
    }

    fn output() -> Output {
        Output {
            json: true,
            integers: IntegerPolicy::Tlc32,
            request: Some(Invocation {
                spec: "S.tla".into(),
                cfg: "S.cfg".into(),
                mode: crate::report::SearchMode::Exhaustive,
                workers: 1,
                frontier: false,
                requested: "CPU (auto)".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        }
    }

    /// A reader of the schema finds each kind of error under the name v0.4.0 gave it, and the
    /// schema lists no kind that no error has
    #[test]
    fn every_eval_error_kind_matches_check_v1_schema() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("docs/schema/check-v1.json");
        let text = std::fs::read_to_string(&path).expect("read check-v1.json");
        let mut schema: Value = serde_json::from_str(&text).expect("parse check-v1.json");
        let listed: BTreeSet<String> = schema["$defs"]["eval_error"]["properties"]["kind"]["enum"]
            .as_array()
            .expect("eval_error kind enum")
            .iter()
            .map(|v| v.as_str().expect("kind string").to_owned())
            .collect();
        close(&mut schema);
        let validator = jsonschema::draft202012::new(&schema).expect("compile check-v1.json");

        let assumption = Verdict::Assumption {
            message: "Assumption A is false".into(),
            error: None,
        };
        let atom = Verdict::InitPropertyError {
            atom: "P: initial predicate".into(),
            message: eval("boom"),
            totals: InitTotals::SoFar,
        };
        let temporal = Verdict::TemporalError {
            property: "Live".into(),
            failure: TableauError::DivisionByZero,
        };
        let spec = Verdict::SpecError {
            message: "StackOverflowError".into(),
        };
        let assert = || CheckError::Raised(TlcError::Assert("no".into()));
        let constraint = NextCause::ConstraintOverflow(Pruner::Constraint);
        let verdicts = [
            (assumption, "assumption"),
            (invariant(eval("boom")), "evaluation"),
            (invariant(overflow()), "int_overflow"),
            (invariant(power()), "int_error"),
            (atom, "property_evaluation"),
            (next(NextCause::Assert, assert()), "assert"),
            (next(NextCause::Eval, eval("boom")), "next_evaluation"),
            (next(NextCause::Module, power()), "int_error"),
            (next(NextCause::Overflow, overflow()), "int_overflow"),
            (next(constraint, overflow()), "int_overflow"),
            (next(NextCause::Composed, overflow()), "int_overflow"),
            (next(NextCause::Eval, overflow()), "next_evaluation"),
            (
                next(NextCause::ConstraintEval(Pruner::Constraint), power()),
                "next_evaluation",
            ),
            (
                next(NextCause::Composed, eval("boom")),
                "composed_evaluation",
            ),
            (
                next(
                    NextCause::Incomplete,
                    CheckError::Incomplete("no value".into()),
                ),
                "incomplete_successor",
            ),
            (
                property(NextCause::Assert, assert()),
                "action_property_assert",
            ),
            (
                property(NextCause::Eval, eval("boom")),
                "action_property_evaluation",
            ),
            (liveness(TlcError::Assert("no".into())), "liveness_assert"),
            (
                liveness(TlcError::Eval("boom".into())),
                "liveness_evaluation",
            ),
            (Verdict::NoNextAction, "no_next_action"),
            (live_init(None), "temporal_evaluation"),
            (
                live_init(Some(InitReported::Invariant("Inv".into()))),
                "temporal_evaluation",
            ),
            (temporal, "temporal_evaluation"),
            (spec, "spec_evaluation"),
            (init(InitStep::Predicate, eval("boom")), "init_evaluation"),
            (init(InitStep::Predicate, overflow()), "int_overflow"),
            (
                init(
                    InitStep::Incomplete,
                    CheckError::Incomplete("no value".into()),
                ),
                "init_evaluation",
            ),
            (
                init(
                    InitStep::Unprintable,
                    CheckError::Unprintable("a set".into()),
                ),
                "init_evaluation",
            ),
            (
                init(state(StateCheck::Constraint), eval("boom")),
                "init_evaluation",
            ),
            (init(state(StateCheck::Constraint), power()), "int_error"),
            (
                init(state(StateCheck::Fingerprint), eval("boom")),
                "init_evaluation",
            ),
            (init(state(StateCheck::View), overflow()), "view_evaluation"),
            (
                init(state(StateCheck::Possible), overflow()),
                "possible_evaluation",
            ),
        ];
        let output = output();
        let evidence = SearchEvidence::default();
        let mut reports: Vec<_> = verdicts
            .iter()
            .map(|(verdict, kind)| {
                let mut report =
                    draft::answered(&output, &AnswerKind::Error, &evidence, 75, [].iter());
                report["error"] = error(output.integers, verdict, "the message");
                (report, *kind)
            })
            .collect();
        for site in [NumeralSite::Spec, NumeralSite::Cfg] {
            let numeral = "99999999999999999999";
            let what = Unread::Numeral { site, numeral };
            let report = draft::unread(&output, UNREAD, &[], what, "the message");
            reports.push((report, "number_too_big"));
        }
        let stops = [
            (
                StopKind::InvariantLevel,
                stop::StopCause::InvariantLevel("Primed"),
                "invariant_level",
            ),
            (
                StopKind::Tautology,
                stop::StopCause::Tautology { warned: &[] },
                "tautology",
            ),
        ];
        for (kind, cause, name) in stops {
            let notice = stop::StopNotice {
                tag: StopTag::Kind(kind),
                message: "the message",
                hint: None,
                cause,
            };
            let report = draft::close_stop(&output, &StopTranscript::new(&[], notice));
            reports.push((report, name));
        }

        let mut emitted = BTreeSet::new();
        for (report, kind) in reports {
            assert_eq!(report["error"]["kind"], kind, "{report:#}");
            let errors: Vec<_> = validator
                .iter_errors(&report)
                .map(|e| format!("{e} at {}", e.instance_path()))
                .collect();
            assert!(errors.is_empty(), "{}\n{report:#}", errors.join("\n"));
            emitted.insert(kind.to_owned());
        }
        assert_eq!(emitted, listed);
    }

    /// Only TLC's 32-bit integers have errors of their own, each with where it was raised
    #[test]
    fn integer_errors_name_their_site_and_operation() {
        let at = |integers, verdict: &Verdict| error(integers, verdict, "the message");
        for (verdict, site, plain) in [
            (
                init(InitStep::Predicate, overflow()),
                "init",
                "init_evaluation",
            ),
            (invariant(overflow()), "invariant", "evaluation"),
            (
                next(NextCause::Overflow, overflow()),
                "next",
                "next_evaluation",
            ),
        ] {
            let tlc = at(IntegerPolicy::Tlc32, &verdict);
            assert_eq!(tlc["kind"], "int_overflow");
            assert_eq!(tlc["site"], site);
            assert_eq!(tlc["computing"], "2147483647+1");
            let math = at(IntegerPolicy::Math, &verdict);
            assert_eq!(math["kind"], plain);
            assert!(math.get("site").is_none() && math.get("computing").is_none());
        }
        let power = at(IntegerPolicy::Tlc32, &invariant(power()));
        assert_eq!(power["site"], "invariant");
        assert!(power.get("computing").is_none(), "{power}");
    }
}
