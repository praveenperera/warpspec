//! `warpspec check` for people
use super::{
    Finished, PAUSED, Render, UNREAD, Unread, deepest, false_check, json, print, tlc, totals,
};
<<<<<<< HEAD
use crate::report::answer::{Answer, CheckTrace, Publication, Resolved, has_counterexample};
||||||| 3e86a7b80
use super::{Finished, Render, UNREAD, Unread, deepest, false_check, json, print, tlc, totals};
use crate::dispatch::Path;
use crate::report::answer::{CheckTrace, Publication, Resolved, has_counterexample};
=======
use crate::dispatch::Path;
use crate::report::answer::{CheckTrace, Publication, Resolved, has_counterexample};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use crate::report::continued;
use crate::report::ran::Ran;
use crate::report::stop::StopCause;
use crate::report::totals::Search;
<<<<<<< HEAD
use crate::report::transcript::{
    Behavior, Failure, Item, Message, StopTranscript, TraceRow, diffed_failure,
};
use crate::report::{Output, Paused, TraceDisplay};
use std::{num::NonZeroU32, process::ExitCode};
||||||| 3e86a7b80
use crate::report::transcript::{Failure, Item, Message, StopTranscript, TraceRow};
use crate::report::{Output, TraceDisplay};
use std::process::ExitCode;
=======
use crate::report::transcript::{Behavior, Failure, Item, Message, StopTranscript, TraceRow};
use crate::report::{Output, TraceDisplay};
use std::process::ExitCode;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_abi::check_order::ContinueExitPolicy;
use warpspec_abi::wire::CheckpointReport;
use warpspec_interp::{
    ContinueFailure, ContinueKind, PostconditionHeld, PostconditionOutcome, Pruner, Simulation,
    Stats, Verdict,
};

pub(in super::super) struct Text<'o>(pub(in super::super) &'o Output);

impl Render for Text<'_> {
    fn answer(&self, finished: &Finished<'_>) -> ExitCode {
        let resolved = finished.resolved;
        let a = resolved.answer;
        let searched = match a {
            Answer::Finished(r) => r.report.stats.workers,
            Answer::Settled(_) => None,
        };
        heading(self.0, searched);
        if let Some(sim) = a.simulation() {
            self.simulation(sim, resolved.code);
        }
        let traced = finished.display == TraceDisplay::Shown
            && (a.alias().is_some() || has_counterexample(a.verdict()) || a.simulation().is_some());
        if let Verdict::Continued(_) = a.verdict() {
            alias_notices(a);
            self.kinds(finished);
        } else if traced {
            traced_answer(finished);
        } else {
            for item in finished.transcript.items() {
                self.brief(finished, item);
            }
        }
        finished.diagnostics.text();
        ExitCode::from(resolved.code)
    }

<<<<<<< HEAD
    fn paused(&self, paused: &Paused, startup: &[Vec<String>]) -> ExitCode {
        heading(self.0, None);
        startup.iter().for_each(|p| print(p));
        let Stats {
            generated,
            distinct,
            depth,
            ..
        } = paused.totals;
        println!("{}", super::paused(paused));
        println!(
            "{generated} states generated, {distinct} distinct states found so far, to depth {depth}."
        );
        println!("Resume with: --recover {}", paused.saved.dir.as_str());
||||||| 3e86a7b80
=======
    fn paused(&self, saved: &CheckpointReport, prints: &[Vec<String>]) -> ExitCode {
        prints.iter().for_each(|p| print(p));
        println!("Search paused. Checkpoint saved in {}", saved.dir.as_str());
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        ExitCode::from(PAUSED)
    }

    fn stop(&self, transcript: &StopTranscript<'_>) -> ExitCode {
        for p in transcript.prints() {
            print(p);
        }
        let stop = &transcript.stop;
        let kind = stop.tag.kind();
        let code = ExitCode::from(kind.exit_code());
        let omitted = match &stop.cause {
            StopCause::Overflow(overflow) => {
                let display = overflow.display(self.0);
                if display == TraceDisplay::Shown {
                    eprint!("{}", overflow.path.text);
                    return code;
                }
                display.omitted()
            }
            StopCause::Other
            | StopCause::NoEngine
            | StopCause::Recovery(_)
            | StopCause::GeneratedModule
            | StopCause::InvariantLevel(_)
            | StopCause::Tautology { .. }
            | StopCause::Config { .. }
            | StopCause::RunnerEncoding(_)
            | StopCause::Checks(_)
            | StopCause::FullTable(_) => None,
        };
        eprintln!("{}: {}", stop.tag.as_wire(), stop.message);
        if let Some(why) = omitted {
            eprintln!("No counterexample trace: {why}.");
        }
        if let Some(hint) = stop.hint {
            eprintln!("hint: {hint}");
        }
        code
    }

    fn unread(&self, _what: Unread<'_>, message: &str, _startup: &[Vec<String>]) -> ExitCode {
        eprintln!("Error: {message}");
        ExitCode::from(UNREAD)
    }
}

/// What to know of the ALIAS's rows before they are shown
fn alias_notices(a: &Answer) {
    let aliased = a.aliased();
    if let Some(error) = json::alias_error(&aliased) {
        println!("Error: {error}.");
    }
    for warning in json::alias_warnings(&aliased) {
        println!("Warning: {warning}");
    }
}

/// The report's first line: what was checked and where. A check no engine took has none
pub(in crate::report) fn heading(output: &Output, searched: Option<NonZeroU32>) {
    let (Some(request), Some(ran)) = (&output.request, Ran::of(output, searched)) else {
        return;
    };
    let file = |path: &str| {
        std::path::Path::new(path)
            .file_name()
            .unwrap_or_default()
            .to_string_lossy()
            .into_owned()
    };
    println!(
        "warpspec {}: {} {} with {} {ran}",
        env!("CARGO_PKG_VERSION"),
        request.mode.verb(),
        file(&request.spec),
        file(&request.cfg),
    );
}

/// An answer with its counterexample, in TLC's plain wording without its startup messages
fn traced_answer(finished: &Finished<'_>) {
    let resolved = finished.resolved;
    let a = resolved.answer;
    alias_notices(a);
    let plain = tlc::PLAIN;
    // the check names actions without their place in the spec
    let unplaced = |row: &TraceRow<'_>| {
        plain.row(&TraceRow {
            source: None,
            ..row.clone()
        });
    };
    // a simulation's error names no initial state, so the state is listed after it
    let mut unnamed = false;
    for item in finished.transcript.items() {
        match item.told() {
            Item::Print { values, .. } => print(values),
            Item::Message(Message::Failed(failure)) => {
                pruner(resolved);
                if let Failure::WalkedInitRaised { name, error, .. } = failure {
                    unnamed = true;
                    println!("Error: Evaluating invariant {name} failed.\n{error}");
                } else {
                    plain.failure(failure);
                }
            }
            Item::Message(Message::Unrecovered(error)) => plain.unrecovered(*error),
            Item::Message(Message::Unresolved(unresolved)) => {
                println!("Error: {}", unresolved.message)
            }
            Item::Message(Message::AlsoViolated(property)) => {
                plain.failure(&Failure::TemporalProperty(property));
            }
            Item::Behavior(behavior) => plain.behavior(*behavior),
            Item::Row(row) if row.in_header && !unnamed => {}
            Item::Row(row) => unplaced(row),
            Item::Unprinted(rows) => {
                plain.behavior(Behavior::Prefix);
                rows.iter().for_each(unplaced);
            }
            Item::Ending(ending) => plain.ending(ending),
            Item::Check(check) => plain.check(check),
            Item::Summary(stats) => println!("{}", totals(stats)),
            Item::InitDone(_)
            | Item::Deepening(_)
            | Item::Coverage(_)
            | Item::Message(
                Message::Startup(_)
                | Message::ComputingInit
                | Message::SimulationInit(_)
                | Message::SearchedLiveness(_)
                | Message::CheckingLiveness(_)
                | Message::LivenessChecked
                | Message::Found(_)
                | Message::Unwritten { .. }
                | Message::Walked(_)
                | Message::Completed
                | Message::Stack(_)
                | Message::Outdegree(..),
            )
            | Item::PastThrow(_) => {}
        }
    }
}

/// Which constraint a simulation's Next error came from, and on which state
fn pruner(resolved: &Resolved<'_>) {
    if resolved.answer.simulation().is_some()
        && let Verdict::NextError {
            action: Some(action),
            cause,
            ..
        } = resolved.answer.verdict()
        && let Some(p) = cause.pruner()
    {
        let constraint = match p {
            Pruner::Constraint => "CONSTRAINT",
            Pruner::ActionConstraint => "ACTION_CONSTRAINT",
        };
        let state = resolved.answer.trace_states();
        println!(
            "Error: Evaluating the {constraint} failed on the successor of state {state} that action {action} built."
        );
    }
}

impl Text<'_> {
    /// An item of an answer whose counterexample, if any, is one block of text
    fn brief(&self, finished: &Finished<'_>, item: &Item<'_>) {
        let resolved = finished.resolved;
        match item.told() {
            Item::Print { values, .. } => print(values),
            // what is false beside a temporal property's error is no message of its own
            Item::Message(Message::Failed(Failure::Initial { .. }))
                if matches!(resolved.answer.verdict(), Verdict::InitTemporalError { .. }) => {}
            Item::Message(Message::Failed(failure @ Failure::AssumptionFalse(_))) => {
                tlc::PLAIN.failure(failure);
            }
            Item::Message(Message::Failed(_)) => {
                println!("{}", resolved.message);
                trace(finished);
            }
            Item::Message(Message::Completed) if self.0.dfid.is_none() => {
                println!("{}", resolved.message);
            }
            Item::Message(Message::Walked(_))
                if matches!(resolved.answer.verdict(), Verdict::Passed)
                    && matches!(resolved.disposition, Publication::Primary) =>
            {
                println!("{}", resolved.message);
            }
            Item::Message(Message::Unresolved(unresolved)) => println!("{}", unresolved.message),
            Item::Message(Message::AlsoViolated(property)) => {
                tlc::PLAIN.failure(&Failure::TemporalProperty(property));
            }
            Item::Check(check) => brief_check(check),
            Item::Summary(stats) => self.totals(resolved, stats),
            Item::InitDone(_)
            | Item::Deepening(_)
            | Item::Behavior(_)
            | Item::Row(_)
            | Item::Unprinted(_)
            | Item::Ending(_)
            | Item::Coverage(_)
            | Item::Message(
                Message::Startup(_)
                | Message::ComputingInit
                | Message::SimulationInit(_)
                | Message::SearchedLiveness(_)
                | Message::CheckingLiveness(_)
                | Message::LivenessChecked
                | Message::Found(_)
                | Message::Unrecovered(_)
                | Message::Unwritten { .. }
                | Message::Walked(_)
                | Message::Completed
                | Message::Stack(_)
                | Message::Outdegree(..),
            )
            | Item::PastThrow(_) => {}
        }
    }

    /// The kinds of failure `--continue` went on past, once with their counts
    fn kinds(&self, finished: &Finished<'_>) {
        for item in finished.transcript.items() {
            if let Item::Message(Message::Found(failures)) = item {
                self.found(finished.resolved, failures);
            } else {
                self.brief(finished, item);
            }
        }
    }

    fn found(&self, resolved: &Resolved<'_>, failures: &[ContinueFailure]) {
        let status = match Search::of(resolved.answer.verdict()) {
            Search::Stopped => "stopped",
            Search::Finished => "completed",
        };
        println!(
            "Model checking {status}. Found {} kinds of error:",
            failures.len()
        );
        for f in failures {
            if let ContinueKind::Invariant(name) = &f.kind {
                println!(
                    "  Invariant {name} is violated in {} states; the shortest trace has {} states.",
                    f.states, f.depth
                );
            }
            let display = self.0.trace_display(f.depth);
            if let Some(why) = display.omitted() {
                println!("No counterexample trace: {why}.");
            } else if display == TraceDisplay::Shown
                && let Some(t) = &f.trace
            {
                let message = continued::message(f, ContinueExitPolicy::RankedPrimary);
                match (diffed_failure(resolved, f), message) {
                    (Some(rows), Some(message)) => {
                        println!("Error: {message}");
                        tlc::PLAIN.behavior(Behavior::Prefix);
                        for row in rows {
                            tlc::PLAIN.row(&TraceRow {
                                source: None,
                                ..row
                            });
                        }
                    }
                    _ => println!("{}", t.text),
                }
            } else if let Some(message) = continued::message(f, ContinueExitPolicy::RankedPrimary) {
                println!("Error: {message}");
            }
        }
    }

    fn simulation(&self, sim: &Simulation, code: u8) {
        if self.0.quiet {
            return;
        }
<<<<<<< HEAD
||||||| 3e86a7b80
        if let Some(r) = &self.0.request {
            let file = |s: &str| {
                std::path::Path::new(s)
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            };
            println!(
                "simulating {} with {} on {}",
                file(&r.spec),
                file(&r.cfg),
                match self.0.path.as_ref().map(|started| &started.path) {
                    Some(Path::Device(_, name)) => name.as_str(),
                    Some(
                        Path::Compiled(_)
                        | Path::Interpreter
                        | Path::Fallback(_)
                        | Path::InitialStates(_),
                    )
                    | None => "the CPU",
                }
            );
        }
=======
        if let Some(r) = &self.0.request {
            let file = |s: &str| {
                std::path::Path::new(s)
                    .file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned()
            };
            println!(
                "simulating {} with {} on {}",
                file(&r.spec),
                file(&r.cfg),
                match self.0.path.as_ref().map(|started| &started.path) {
                    Some(Path::Device(_, name)) => name.as_str(),
                    Some(
                        Path::Compiled
                        | Path::Interpreter
                        | Path::Fallback(_)
                        | Path::InitialStates(_),
                    )
                    | None => "the CPU",
                }
            );
        }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        if code == 0 {
            println!(
                "Simulation completed. No error has been found in {} behaviors of up to {} steps.",
                sim.stats.traces_completed, sim.depth
            );
        }
        let aril = if sim.aril > 0 {
            format!(" --aril {}", sim.aril)
        } else {
            String::new()
        };
        println!(
            "{} states generated; rerun with --seed {}{aril} to reproduce it.",
            sim.stats.states_generated, sim.seed
        );
    }

    fn totals(&self, resolved: &Resolved<'_>, stats: &Stats) {
        if let Some(dfid) = self.0.dfid {
            return dfid.totals(resolved, stats);
        }
        println!("{}", totals(stats));
        if self.0.continued.is_some() {
            println!("{}", deepest(stats));
        }
    }
}

/// The counterexample as one block, or why there is none
fn trace(finished: &Finished<'_>) {
    if let Some(why) = finished.display.omitted() {
        println!("No counterexample trace: {why}.");
    } else if finished.display == TraceDisplay::Shown {
        match finished.resolved.answer.check_trace() {
            Some(CheckTrace::Initial(state)) => {
                println!("While working on the initial state:\n{}", state.text)
            }
            Some(CheckTrace::Behavior(t)) => println!("{}", t.text),
            None => {}
        }
    }
}

fn brief_check(p: &PostconditionOutcome) {
    match &p.held {
        PostconditionHeld::True | PostconditionHeld::Refused(_) => {}
        PostconditionHeld::False => println!("{}", false_check(p)),
        PostconditionHeld::Failed { message, .. } => println!(
            "Evaluating postcondition {} at {} failed.\n{message}",
            p.name, p.at
        ),
    }
}
