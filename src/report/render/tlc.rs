//! TLC's messages, framed under `-tool` and plain otherwise
//!
//! This module alone knows TLC's message numbers, classes and frames
use super::{Finished, PAUSED, Render, UNREAD, Unread, deepest, false_check, print, totals};
use crate::progress::{Deepening, grouped};
use crate::report::Paused;
use crate::report::answer::{ResolutionRaised, Rows, Unresolved};
use crate::report::stop::{ConfigFault, StopCause, StopNotice};
use crate::report::transcript::{
    ActionSource, Behavior, Failure, InitCheck, Interruption, Item, Message, OrderedTranscript,
    Raising, Stack, StopTranscript, TraceEnding, TraceRow, Walked,
};
use crate::tlc::tool::Printer;
use std::fmt::Display;
use std::io;
use std::process::ExitCode;
use std::sync::atomic::Ordering;
use std::time::{Duration, SystemTime};
use warpspec_abi::finalization::CheckKind;
<<<<<<< HEAD
use warpspec_abi::stop::{GENERATION_STOP_HINT, StopKind};
use warpspec_abi::wire::{StopDisposition, StopTag};
||||||| 3e86a7b80
use warpspec_abi::stop::StopKind;
use warpspec_abi::wire::{StopDisposition, StopTag};
=======
use warpspec_abi::stop::StopKind;
use warpspec_abi::wire::{CheckpointReport, StopDisposition, StopTag};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use warpspec_interp::{
    CheckError, CheckMessages, ConfigFault as SpecConfigFault, CoverageReport, DiagnosticStack,
    EvaluationDiagnostic, InitCount, InitDiagnostic, InitialContext, NonBooleanInit, NumeralSite,
    PostconditionHeld, PostconditionOutcome, RowFault, SpecLoc, Stats, TableauError,
};
use warpspec_syntax::cfg::ErrorKind;
use warpspec_value::{TlcError, TlcException};

/// TLC's message stream, framed where `true`
#[derive(Clone, Copy)]
pub(crate) struct Stream(bool);

/// The wording of TLC's messages without their frames
pub(super) const PLAIN: Stream = Stream(false);

impl Stream {
    pub(crate) fn new(framed: bool) -> Self {
        Self(framed)
    }

    /// Whether its messages are framed, as under `-tool`
    pub(crate) fn framed(self) -> bool {
        self.0
    }

    fn emit(self, id: u16, class: u8, text: impl Display) {
        if self.0 {
            println!("@!@!@STARTMSG {id}:{class} @!@!@\n{text}\n@!@!@ENDMSG {id} @!@!@");
        } else {
            let prefix = match class {
                1 => "Error: ",
                3 => "Warning: ",
                4 => "State ",
                _ => "",
            };
            println!("{prefix}{text}");
        }
    }
    fn version(self) {
        self.emit(
            2262,
            0,
            concat!("TLC2 Version warpspec ", env!("CARGO_PKG_VERSION")),
        );
    }

    /// A command line TLC refuses
    pub(crate) fn bad_command(self, error: impl Display) -> ExitCode {
        self.version();
        let prefix = if self.0 { "Error: " } else { "" };
        self.emit(
            1102,
            1,
            format_args!("{prefix}{error}\nUsage: warpspec tlc [-help] [-option] inputfile"),
        );
        ExitCode::FAILURE
    }

    /// A message of warpspec's own among TLC's
    pub(crate) fn notice(self, text: impl Display) {
        self.emit(1000, 0, text);
    }

    /// A message that holds another under its own code
    fn nested(self, id: u16, prefix: &str, (code, reason): (u16, &dyn Display), suffix: &str) {
        if self.0 && code != 1000 {
            self.emit(id, 1, format_args!("{prefix}@!@!@STARTMSG {code}:0 @!@!@\n{reason}\n@!@!@ENDMSG {code} @!@!@{suffix}"));
        } else {
            self.emit(id, 1, format_args!("{prefix}{reason}{suffix}"));
        }
    }

    fn unexpected(self, class: &str, code: u16, error: &dyn Display) {
        self.exception(CONSOLE, class, (code, error));
    }

    /// An exception with no message, which Java shows as its class
    fn unexplained(self, class: &str) {
        let prefix = exception_heading(CONSOLE, class);
        self.emit(1000, 1, format_args!("{prefix}{class}\n"));
    }

    fn exception(self, context: &str, class: &str, reason: (u16, &dyn Display)) {
        let prefix = exception_heading(context, class);
        self.nested(1000, &format!("{prefix}: "), reason, "");
    }

    pub(super) fn failure(self, failure: &Failure<'_>) {
        match failure {
            Failure::AssumptionRaised { expression, error } => self.nested(
                2105,
                &format!("Evaluating assumption {expression} failed.\n"),
                raised(error),
                "",
            ),
            Failure::AssumptionFalse(message) => self.emit(2104, 1, format_args!("{message}.")),
            Failure::Spec(message) => self.emit(1000, 1, message),
            Failure::Tableau(error) => self.tableau(error),
            Failure::NoNextAction(message) => self.emit(2115, 1, message),
            Failure::Invariant(name) => {
                self.emit(2110, 1, format_args!("Invariant {name} is violated."))
            }
            Failure::Deadlock => self.emit(2114, 1, "Deadlock reached."),
            Failure::Initial { check, state } => {
                let (id, kind, name) = match check {
                    InitCheck::Invariant(name) => (2107, "Invariant", name),
                    InitCheck::Property(name) => (2108, "Property", name),
                };
                self.emit(
                    id,
                    1,
                    format_args!("{kind} {name} is violated by the initial state:\n{state}"),
                );
            }
            Failure::ActionProperty(name) => {
                self.emit(2112, 1, format_args!("Action property {name} is violated."))
            }
            Failure::TemporalProperty(name) => self.emit(
                2116,
                1,
                format_args!("Temporal property {name} was violated.\n"),
            ),
            Failure::TemporalProperties(names) => {
                self.emit(2116, 1, format_args!("{}\n", names.message()))
            }
            Failure::InvariantRaised { name, error } => self.nested(
                2111,
                &format!("Evaluating invariant {name} failed.\n"),
                raised(error),
                "",
            ),
            Failure::WalkedInitRaised { error, state, .. } => self.emit(
                2102,
                1,
                format_args!("{error}\nWhile working on the initial state:\n{state}"),
            ),
            Failure::ActionPropertyRaised { name, error } => self.nested(
                2113,
                &format!("Evaluating action property {name} failed.\n"),
                raised(error),
                "",
            ),
            Failure::NextRaised(error) => self.next(error),
            Failure::WalkRaised(error) => self.unexpected(EVAL, check_code(error), error),
            Failure::WalkedAtomRaised(error) => self.unexpected(EVAL, fault_code(error), error),
            Failure::InitIncomplete { state: None, .. } => self.emit(
                2106,
                1,
                "State is not completely specified by the initial predicate.",
            ),
            Failure::InitIncomplete {
                message,
                state: Some(state),
            } => self.emit(
                2102,
                1,
                format_args!("{message}\nWhile working on the initial state:\n{state}\n"),
            ),
            Failure::InitRaised {
                during,
                error,
                diagnostic,
            } => self.init_raised(*during, error, *diagnostic),
            Failure::InitTemporalRaised {
                error,
                state: Some(state),
            } => self.emit(
                2102,
                1,
                format_args!("{error}\nWhile working on the initial state:\n{state}"),
            ),
            Failure::InitTemporalRaised { error, state: None } => match error {
                TlcError::Undefined(_) => self.emit(fault_code(error), 1, error),
                _ => self.nested(1000, "", (fault_code(error), error), ""),
            },
            Failure::LivenessRaised { error, stacked } => {
                if *stacked {
                    self.unplaced();
                }
                self.emit(
                    fault_code(error),
                    1,
                    match error {
                        TlcError::Assert(_) => "The first argument of Assert evaluated to FALSE.",
                        other => other.message(),
                    },
                );
            }
        }
    }

    fn init_raised(
        self,
        during: Raising<'_>,
        error: &CheckError,
        diagnostic: Option<&InitDiagnostic>,
    ) {
        let prefix = match during {
            Raising::Unsaid => String::new(),
            Raising::Init => "Evaluating Init failed: ".into(),
            Raising::Invariant(name) => {
                format!("Evaluating invariant {name} failed on an initial state:\n")
            }
        };
        if let Some(InitDiagnostic::Evaluation {
            context,
            diagnostic,
            ..
        }) = diagnostic
            && let InitialContext::AtState(state) = context.as_ref()
        {
            let suffix = format!("\nWhile working on the initial state:\n{}\n", state.text);
            self.nested(2102, &prefix, raised(&diagnostic.fault), &suffix);
        } else if let Some(InitDiagnostic::Predicate { message, form, .. }) = diagnostic {
            let code = match form {
                NonBooleanInit::Uncoded => 1000,
                NonBooleanInit::Found => 2247,
                NonBooleanInit::Applied => 2248,
            };
            self.nested(1000, &prefix, (code, message), "");
        } else {
            self.nested(1000, &prefix, raised(error), "");
        }
    }

    // DFID names a failed check without nesting its cause. Exceptions that escape
    // the step instead carry the context and class from MP.ECGeneralMsg
    fn dfid_failure(self, failure: &Failure<'_>) {
        match failure {
            Failure::InvariantRaised { name, .. } => {
                self.emit(2111, 1, format_args!("Evaluating invariant {name} failed."))
            }
            Failure::ActionPropertyRaised { name, .. } => self.emit(
                2113,
                1,
                format_args!("Evaluating action property {name} failed."),
            ),
            Failure::NextRaised(error) => match error.exception() {
                Some(exception) => self.exception(
                    "The error occurred when TLC was computing the set of next states.",
                    // FastTool sets no source. Only the later CallStackTool pass
                    // wraps a value operation in a FingerprintException
                    match (error, exception) {
                        (CheckError::Raised(TlcError::Sourced(_)), _)
                        | (_, TlcException::Runtime) => "java.lang.RuntimeException",
                        (_, TlcException::Eval | TlcException::Fingerprint) => {
                            exception.java_class()
                        }
                    },
                    raised(error),
                ),
                None => self.emit(check_code(error), 1, error),
            },
            Failure::AssumptionFalse(_)
            | Failure::AssumptionRaised { .. }
            | Failure::Spec(_)
            | Failure::Tableau(_)
            | Failure::NoNextAction(_)
            | Failure::Invariant(_)
            | Failure::Deadlock
            | Failure::Initial { .. }
            | Failure::ActionProperty(_)
            | Failure::TemporalProperty(_)
            | Failure::TemporalProperties(_)
            | Failure::WalkedAtomRaised(_)
            | Failure::WalkedInitRaised { .. }
            | Failure::WalkRaised(_)
            | Failure::InitIncomplete { .. }
            | Failure::InitRaised { .. }
            | Failure::InitTemporalRaised { .. }
            | Failure::LivenessRaised { .. } => self.failure(failure),
        }
    }

    /// `ModelChecker` reports an exception computing a successor as unexpected, inside a
    /// `RuntimeException` frame, unless it is a standard module's `EvalException`
    fn next(self, error: &CheckError) {
        let code = check_code(error);
        let unexpected = match error {
            CheckError::NonBoolean(_) | CheckError::NoChoice(_) => true,
            CheckError::Raised(error) => match error.class().tlc_exception() {
                Some(TlcException::Runtime | TlcException::Fingerprint) => true,
                Some(TlcException::Eval) | None => false,
            },
            CheckError::Incomplete(_) | CheckError::Unprintable(_) => false,
        };
        if unexpected {
            self.unexpected("java.lang.RuntimeException", code, error);
        } else {
            self.emit(code, 1, error);
        }
    }

    fn tableau(self, error: &TableauError) {
        let code = match error {
            TableauError::NotBoolean(_) => 2215,
            TableauError::ActionForm => 2214,
            TableauError::StackOverflow => 1005,
            TableauError::CannotHandleFormula(_) => 2213,
            TableauError::Eval(_) => 1000,
            TableauError::DivisionByZero => return self.unexpected(EVAL, 2179, error),
        };
        self.emit(code, 1, error);
    }

    pub(super) fn unrecovered(self, error: Interruption<'_>) {
        match error {
            Interruption::Raised(error) => self.unexpected(EVAL, fault_code(error), error),
            Interruption::TooManyNextStates => self.unexpected(
                "java.lang.RuntimeException",
                1000,
                &"Too many possible next states for the last state in the trace.",
            ),
            Interruption::MissingState => {
                self.emit(1000, 1, "TLC could not recover the next state.")
            }
            Interruption::MissingInitialState => {
                self.emit(1000, 1, "TLC could not recover the initial state.")
            }
        }
    }

    /// The exception that ends TLC's trace at the state `fault` is about
    fn threw(self, fault: &RowFault) {
        match fault {
            RowFault::Format { thrown, .. } => self.unexpected(thrown.class, 1000, thrown),
            RowFault::View(error) => {
                let class = match error.class().tlc_exception() {
                    Some(TlcException::Runtime) | None => "java.lang.RuntimeException",
                    Some(e @ (TlcException::Eval | TlcException::Fingerprint)) => e.java_class(),
                };
                self.unexpected(class, fault_code(error), error);
            }
            RowFault::Recursion { .. } => self.unexplained("java.lang.StackOverflowError"),
            RowFault::Unreproduced { .. } => {}
        }
    }

    pub(super) fn unresolved(self, unresolved: &Unresolved) {
        let Unresolved {
            message,
            code,
            raised,
        } = unresolved;
        match raised {
            ResolutionRaised::Caught => self.emit(*code, 1, message),
            ResolutionRaised::Uncaught => {
                self.unexpected("java.lang.RuntimeException", *code, message)
            }
        }
    }

    pub(super) fn behavior(self, behavior: Behavior) {
        match behavior {
            Behavior::Prefix => self.emit(2121, 1, "The behavior up to this point is:"),
            Behavior::Counterexample => self.emit(
                2264,
                1,
                "The following behavior constitutes a counter-example:\n",
            ),
            Behavior::ErrorState => self.emit(2120, 0, "The error state is:\n"),
        }
    }

    pub(super) fn row(self, row: &TraceRow<'_>) {
        let TraceRow {
            number,
            action,
            source,
            variables,
            in_header: _,
            alone,
            fault: _,
        } = row;
        match source {
            _ if *alone => self.emit(2216, 4, format_args!(":\n{variables}")),
            Some(ActionSource { name, at }) => self.emit(
                2217,
                4,
                format_args!("{number}: <{name} {at}>\n{variables}"),
            ),
            None => self.emit(2217, 4, format_args!("{number}: <{action}>\n{variables}")),
        }
    }

    pub(super) fn ending(self, ending: &TraceEnding<'_>) {
        match ending {
            TraceEnding::Stutters { number, .. } => {
                self.emit(2218, 4, format_args!("{number}: Stuttering"));
            }
            TraceEnding::BackTo {
                state,
                action,
                source,
            } if self.0 => {
                let at = source.map(|at| format!(" {at}")).unwrap_or_default();
                self.emit(
                    2122,
                    4,
                    format_args!("{state}: Back to state: <{action}{at}>\n"),
                );
            }
            TraceEnding::BackTo { state, action, .. } => {
                println!("Back to state {state}: <{action}>\n");
            }
        }
    }

    pub(super) fn check(self, p: &PostconditionOutcome) {
        match &p.held {
            PostconditionHeld::True => {}
            PostconditionHeld::False => self.emit(
                match p.kind {
                    CheckKind::Possible => 2780,
                    CheckKind::Postcondition | CheckKind::TraceDump => 2404,
                },
                1,
                false_check(p),
            ),
            PostconditionHeld::Failed { message } => self.nested(
                2405,
                &format!("Evaluating postcondition {} at {} failed.\n", p.name, p.at),
                raised(message),
                "",
            ),
            PostconditionHeld::Refused(why) => self.emit(1000, 1, why),
        }
    }

    fn stack(self, stack: &Stack<'_>) {
        match stack {
            Stack::Unknown => self.unplaced(),
            Stack::Caught(diagnostic) => self.caught(diagnostic),
            Stack::Dfid(stack) => match stack {
                DiagnosticStack::Nested(frames) => self.frames(frames.iter()),
                DiagnosticStack::Fingerprint {
                    frames,
                    source,
                    pushed,
                } => self.frames(frames.iter().chain(source).chain(pushed)),
                DiagnosticStack::State { source } => self.frames(std::iter::once(source)),
            },
            Stack::Frames(frames) => self.frames(frames.iter()),
        }
    }

    fn unplaced(self) {
        self.emit(
            2103,
            1,
            "The error occurred when TLC was evaluating the nested expressions.",
        );
    }

    fn caught(self, EvaluationDiagnostic { stack, fault }: &EvaluationDiagnostic) {
        let at = match stack {
            DiagnosticStack::Fingerprint {
                frames,
                source,
                pushed,
            } => positions(frames.iter().chain(source).chain(pushed)),
            // `FingerprintException.getTrace` with no call stack numbers its one entry itself
            DiagnosticStack::State { source } => format!("0) {}", source.location()),
            DiagnosticStack::Nested(frames) => return self.frames(frames.iter()),
        };
        self.emit(2147, 1, format_args!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n{at}\n\nReason:\n{fault}"));
    }

    fn frames<'a>(self, frames: impl Iterator<Item = &'a SpecLoc>) {
        let mut stack = positions(frames);
        if stack.is_empty() {
            stack.push_str("    The error call stack is empty.");
        }
        self.emit(2103, 1, format_args!("The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{stack}\n"));
    }

    fn walked(self, walked: &Walked<'_>) {
        let Walked {
            simulation,
            code,
            lasso,
            unresolved,
        } = walked;
        let stats = &simulation.stats;
        let generated = stats.states_generated;
        let count = stats.traces_completed
            + u64::from(stats.initial.is_some() && stats.failing_trace.is_some());
        let closes = !unresolved || stats.failing_trace.is_some();
        if closes {
            self.walking(count, generated);
        }
        if *code == 0 {
            self.walking(count, generated);
        }
        // a failed behavior prints the totals itself, and the others once the run ends
        if *code != 10 && closes {
            let seed = simulation.seed as i64;
            let aril = simulation.aril;
            self.emit(2210, 0, format_args!("The number of states generated: {generated}\nSimulation using seed {seed} and aril {aril}"));
        }
        if *lasso && !unresolved {
            self.walking(count, generated);
        }
    }

    pub(crate) fn simulation_init(self, generated: u64) {
        self.emit(
            2269,
            0,
            format_args!("Computed {generated} initial states..."),
        );
    }

    /// A simulation's counts, which TLC gives in the form of a search's with the states it does
    /// not count as -1
    pub(crate) fn walking(self, behaviors: u64, generated: u64) {
        self.emit(2209, 0, format_args!("Progress({behaviors}) at {}: {generated} states generated, -1 distinct states found, -1 states left on queue.", now()));
    }

    pub(crate) fn computing_init(self) {
        self.emit(2189, 0, "Computing initial states...");
    }

    fn searched_liveness(self, stats: &Stats) {
        // TLC gives just the counts here, not the closing rates
        self.progress(
            stats.depth,
            format_args!(
                "{} states generated, {} distinct states found, {} states left on queue.",
                grouped(stats.generated),
                grouped(stats.distinct),
                grouped(stats.queue)
            ),
        );
    }
    fn checking_liveness(self, stats: &Stats) {
        self.emit(2192,0,format_args!("Checking temporal properties for the complete state space with {} total distinct states at ({})",stats.distinct,now()));
    }
    /// Init and each action with where the spec writes it and how many new states it found
    /// of those it generated. TLC's counts of each subexpression, variable and invariant have
    /// no counterpart
    fn coverage(self, coverage: &CoverageReport, elapsed: Duration) {
        self.emit(
            2201,
            0,
            format_args!("The coverage statistics at {} (see https://explain.tlapl.us/module-coverage-statistics for how to interpret the following statistics).", now()),
        );
        for (i, a) in coverage.actions.iter().enumerate() {
            self.emit(
                if i == 0 { 2773 } else { 2772 },
                0,
                format_args!("<{}>: {}:{}", a.placed(), a.distinct, a.generated),
            );
        }
        let (code, text) = coverage_end(elapsed);
        self.emit(code, 0, text);
    }
    fn liveness_checked(self) {
        self.emit(
            2267,
            0,
            format_args!("Finished checking temporal properties at {}", now()),
        );
    }
    pub(crate) fn dfid_init(self, count: InitCount) {
        self.emit(
            2208,
            0,
            format_args!(
                "Finished computing initial states: {} states generated, with {} of them distinct.",
                count.generated, count.distinct
            ),
        );
    }
    pub(crate) fn deepening(self, level: &Deepening) {
        self.emit(
            2205,
            0,
            format_args!(
                "Starting level {}: {} states generated, {} distinct states found.",
                level.depth, level.generated, level.distinct
            ),
        );
    }
    /// The depth-first checker counts neither a depth nor a queue
    pub(crate) fn dfid_progress(self, generated: u64, distinct: u64) {
        if self.0 {
            self.emit(
                2206,
                0,
                format_args!(
                    "Progress(-1) at {}: {generated} states generated, {distinct} distinct states found, -1 states left on queue.",
                    now()
                ),
            );
        } else {
            self.emit(
                2206,
                0,
                format_args!(
                    "Progress: {generated} states generated, {distinct} distinct states found."
                ),
            );
        }
    }
    pub(crate) fn init(self, init: InitCount) {
        let n = init.distinct;
        let plural = if init.generated == 1 { "" } else { "s" };
        if n == init.generated {
            self.emit(2190,0,format_args!("Finished computing initial states: {n} distinct state{plural} generated at {}.",now()));
        } else {
            self.emit(2191,0,format_args!("Finished computing initial states: {} state{plural} generated, with {n} of them distinct at {}.",init.generated,now()));
        }
    }

    fn closing_progress(self, stats: &Stats, elapsed: Duration) {
        // TLC resets the rate counters at close and measures from the start of the run
        let rate = |count| Rate {
            count,
            a_second: if elapsed.is_zero() {
                0.0
            } else {
                count as f64 / elapsed.as_secs_f64()
            },
        };
        self.searching(
            stats.depth,
            stats.queue,
            [rate(stats.generated), rate(stats.distinct)],
        );
    }

    fn progress(self, depth: u64, counts: impl Display) {
        // the first worker level is one even when the final graph depth is zero
        let depth = depth.max(1);
        self.emit(
            2200,
            0,
            format_args!("Progress({depth}) at {}: {counts}", now()),
        );
    }

    /// A search's counts among TLC's messages, with its rates a minute
    pub(crate) fn searching(self, depth: u64, queue: u64, [generated, distinct]: [Rate; 2]) {
        self.progress(
            depth,
            format_args!(
                "{} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
                grouped(generated.count),
                generated.a_minute(),
                grouped(distinct.count),
                distinct.a_minute(),
                grouped(queue)
            ),
        );
    }
}

/// A count and how fast it grows
pub(crate) struct Rate {
    pub(crate) count: u64,
    pub(crate) a_second: f64,
}

impl Rate {
    fn a_minute(&self) -> String {
        grouped((self.a_second * 60.) as u64)
    }
}

const EVAL: &str = "tlc2.tool.EvalException";

const CONSOLE: &str = "See the User Output or TLC Console for clues to what happened.";

/// TLC's message of an exception it expected nowhere, up to what the exception says
fn exception_heading(context: &str, class: &str) -> String {
    format!(
        "TLC threw an unexpected exception.\n\
         This was probably caused by an error in the spec or model.\n\
         {context}\nThe exception was a {class}\n"
    )
}

fn positions<'a>(frames: impl Iterator<Item = &'a SpecLoc>) -> String {
    frames
        .enumerate()
        .map(|(i, at)| format!("{i}. {at}\n"))
        .collect()
}

fn check_code(message: &CheckError) -> u16 {
    match message {
        CheckError::Raised(error) => fault_code(error),
        CheckError::Incomplete(_) => 2109,
        CheckError::NonBoolean(_) => 2215,
        CheckError::NoChoice(_) | CheckError::Unprintable(_) => 1000,
    }
}
fn fault_code(f: &TlcError) -> u16 {
    f.message_code().unwrap_or(1000)
}

fn raised(error: &CheckError) -> (u16, &dyn Display) {
    (check_code(error), error)
}

/// `warpspec tlc`'s report on standard output, which `printer` started
pub(crate) struct Tlc<'p>(pub(crate) &'p Printer);

impl Render for Tlc<'_> {
    fn answer(&self, finished: &Finished<'_>) -> ExitCode {
        let resolved = finished.resolved;
        let live = self.0.live();
        if !live.started() {
            self.preamble();
            self.start(&resolved.warnings, None);
        }
        for item in live.rest(finished.transcript) {
            self.item(item, resolved.rows);
        }
        self.finish(resolved.code)
    }

    fn paused(&self, saved: &CheckpointReport, prints: &[Vec<String>]) -> ExitCode {
        let live = self.0.live();
        if !live.started() {
            self.preamble();
            self.start(&[], None);
        }
        let rest: Vec<_> = prints.iter().skip(live.prints()).collect();
        if let Err(e) = self.0.write_user(&rest) {
            return self.write_fault(e);
        }
        rest.iter().for_each(|p| self.print(p));
        println!("Search paused. Checkpoint saved in {}", saved.dir.as_str());
        ExitCode::from(PAUSED)
    }

    fn stop(&self, transcript: &StopTranscript<'_>) -> ExitCode {
        let prints = self.0.live().rest_of_stop(transcript);
        let stop = &transcript.stop;
        match &stop.cause {
            StopCause::Config {
                fault: ConfigFault::File(kind),
                ..
            } => self.unread_config(*kind, stop.message),
            StopCause::Config { fault, warned } => {
                let id = match fault {
                    ConfigFault::ConstantCheck => 2230,
                    ConfigFault::MissingNext => 2232,
                    ConfigFault::Spec(fault) => spec_config_code(*fault),
                    ConfigFault::File(_) => BAD_CONFIG,
                };
                self.startup(id, stop, &prints, warned)
            }
            StopCause::Tautology { warned } => self.startup(2253, stop, &prints, warned),
            StopCause::Other
            | StopCause::Recovery(_)
            | StopCause::NoEngine
            | StopCause::GeneratedModule
            | StopCause::InvariantLevel(_)
            | StopCause::RunnerEncoding(_)
            | StopCause::Checks(_)
            | StopCause::Overflow(_)
            | StopCause::FullTable(_) => self.stopped(stop, &prints),
        }
    }

    fn paused(&self, paused: &Paused, startup: &[Vec<String>]) -> ExitCode {
        let live = self.0.live();
        if !live.started() {
            self.preamble();
            self.start(&[], None);
        }
        let prints: Vec<_> = live.rest_of_startup(startup).iter().collect();
        if let Err(e) = self.0.write_user(&prints) {
            return self.write_fault(e);
        }
        prints.iter().for_each(|p| self.print(p));
        let s = self.stream();
        s.emit(2199, 0, totals(&paused.totals));
        s.emit(
            1000,
            0,
            format_args!(
                "{} Resume it with: -recover {}",
                super::paused(paused),
                paused.saved.dir.as_str()
            ),
        );
        self.finish(PAUSED)
    }

    fn unread(&self, what: Unread<'_>, message: &str, _startup: &[Vec<String>]) -> ExitCode {
        self.preamble();
        if let Err(e) = self.0.take_user_files() {
            return self.write_fault(e);
        }
        let id = match what {
            Unread::Numeral {
                site: NumeralSite::Cfg,
                ..
            }
            | Unread::CfgSet => {
                self.opening(None);
                1000
            }
            Unread::Numeral {
                site: NumeralSite::Spec,
                ..
            } => {
                self.start(&[], None);
                2265
            }
        };
        self.stream().emit(id, 1, message);
        self.finish(UNREAD)
    }
}

const BAD_CONFIG: u16 = 5002;

/// TLC's message code for a configuration error (`EC.TLC_CONFIG_*`)
fn spec_config_code(fault: SpecConfigFault) -> u16 {
    match fault {
        SpecConfigFault::ReplacementArity => 2225,
        SpecConfigFault::TakesArguments => 2228,
        SpecConfigFault::Undefined => 2229,
        SpecConfigFault::HasValue => 2230,
        SpecConfigFault::MissingInit => 2231,
        SpecConfigFault::IsConstant => 2233,
        SpecConfigFault::NotBoolean => 2236,
        SpecConfigFault::TriviallyFalse => 2237,
        SpecConfigFault::ActionConjunct => 2239,
        SpecConfigFault::NonConstantReplacement => 2281,
        SpecConfigFault::General => BAD_CONFIG,
    }
}

impl Tlc<'_> {
    fn stream(&self) -> Stream {
        self.0.stream
    }

    fn item(&self, item: &Item<'_>, rows: Rows) {
        let s = self.stream();
        let dfid = self.0.dfid.is_some();
        match item {
            Item::Print { values, .. } => self.print(values),
            Item::Message(message) => self.message(message),
            Item::Behavior(behavior) => s.behavior(*behavior),
            Item::Row(TraceRow {
                in_header: true, ..
            }) => {}
            Item::Row(row) if rows == Rows::Bare => {
                s.emit(2216, 4, format_args!("{}:\n{}", row.number, row.variables))
            }
            // DFID's invariant printer leaves the action field blank
            Item::Row(row) if dfid => {
                s.emit(2217, 4, format_args!("{}: \n{}", row.number, row.variables))
            }
            Item::Row(row) => s.row(row),
            Item::Unprinted(_) => {}
            Item::Ending(ending) => {
                s.ending(ending);
                if matches!(ending, TraceEnding::Stutters { warn: true, .. }) && self.0.warn {
                    self.warning(2257, "The stuttering counterexample above may be caused by the absence of a behavior specification (SPECIFICATION). Only INIT and NEXT have been provided, so TLC permits infinite stuttering. To rule out such counterexamples, use SPECIFICATION Spec, with Spec asserting a suitable fairness constraint (compare Chapter 8, page 87ff of Specifying Systems at https://lamport.azurewebsites.net/tla/book.html).");
                }
            }
            Item::PastThrow(_) => {}
            Item::InitDone(count) if dfid => s.dfid_init(*count),
            Item::InitDone(count) => s.init(*count),
            Item::Deepening(level) => s.deepening(level),
            Item::Check(check) => s.check(check),
            Item::Coverage(coverage) => s.coverage(coverage, self.0.started.elapsed()),
            Item::Summary(stats) if dfid => {
                if s.0 {
                    s.dfid_progress(stats.generated, stats.distinct);
                }
                s.emit(
                    2204,
                    0,
                    format_args!(
                        "{} states generated, {} distinct states found.",
                        stats.generated, stats.distinct
                    ),
                );
            }
            Item::Summary(stats) => {
                if s.0 {
                    s.closing_progress(stats, self.0.started.elapsed());
                }
                s.emit(2199, 0, totals(stats));
                s.emit(2194, 0, deepest(stats));
            }
        }
    }

    fn message(&self, message: &Message<'_>) {
        let s = self.stream();
        match message {
            Message::Startup(messages) => self.warnings(messages),
            // the depth-first checker says only that they are done
            Message::ComputingInit if self.0.dfid.is_some() => {}
            Message::ComputingInit => s.computing_init(),
            Message::SimulationInit(generated) => s.simulation_init(*generated),
            Message::SearchedLiveness(stats) => s.searched_liveness(stats),
            Message::CheckingLiveness(stats) => s.checking_liveness(stats),
            Message::LivenessChecked => s.liveness_checked(),
            Message::Failed(failure) if self.0.dfid.is_some() => s.dfid_failure(failure),
            Message::Failed(failure) => s.failure(failure),
            // TLC lists every failure where it met it
            Message::Found(_) => {}
            Message::Unrecovered(error) => s.unrecovered(*error),
            Message::Unwritten {
                number,
                fault: RowFault::Unreproduced { format, why },
            } => self.warning(
                1000,
                format_args!(
                    "State {number} prints its variables, as the ALIAS's _format {format} is not \
                     reproduced: {why}."
                ),
            ),
            Message::Unwritten { fault, .. } => s.threw(fault),
            Message::Unresolved(unresolved) => s.unresolved(unresolved),
            Message::AlsoViolated(property) => s.failure(&Failure::TemporalProperty(property)),
            Message::Walked(walked) => s.walked(walked),
            Message::Completed => s.emit(
                2193,
                0,
                "Model checking completed. No error has been found.",
            ),
            Message::Stack(stack) => s.stack(stack),
            Message::Outdegree(mean, min, max, p95) => s.emit(2268, 0, format_args!("The average outdegree of the complete state graph is {mean} (minimum is {min}, the maximum {max} and the 95th percentile is {p95}).")),
        }
    }

    /// One of the spec's prints, which a `-userFile` takes instead
    fn print(&self, values: &[String]) {
        if self.0.prints_to_console() {
            print(values);
        }
    }

    /// Shows what comes before a search that `engine` runs, as its live progress starts
    pub(crate) fn head(&self, opening: &OrderedTranscript<'_>, stale: &[String], engine: &str) {
        self.preamble();
        self.start(stale, Some(engine));
        for item in opening.items() {
            self.item(item, Rows::Full);
        }
    }

    fn preamble(&self) {
        self.stream().version();
        if self.0.warn {
            for (flag, why) in &self.0.warnings {
                self.stream()
                    .emit(1000, 3, format_args!("{flag} is ignored: {why}"));
            }
        }
    }
    fn opening(&self, engine: Option<&str>) {
        let s = self.stream();
        let engine = engine.map_or(String::new(), |e| format!(" ({e})"));
        if self.0.dfid.is_some() {
            s.emit(
                2271,
                0,
                format_args!(
                    "Running depth-first search Model-Checking with 1 worker on the CPU{engine}."
                ),
            );
            return;
        }
        let n = self.0.workers;
        let plural = if n == 1 { "" } else { "s" };
        if let Some(seed) = self.0.simulation_seed {
            s.emit(
                2188,
                0,
                format_args!(
                    "Running Random Simulation with seed {seed} with {n} worker{plural} on the CPU."
                ),
            );
            return;
        }
        s.emit(
            2187,
            0,
            format_args!(
                "Running breadth-first search Model-Checking with {n} worker{plural} on the CPU{engine}."
            ),
        );
    }
    fn start(&self, notes: &[String], engine: Option<&str>) {
        self.opening(engine);
        let s = self.stream();
        s.emit(2220, 0, "Starting SANY...");
        for note in notes {
            s.emit(1000, 3, note);
        }
        s.emit(2219, 0, "SANY finished.");
        s.emit(2185, 0, format_args!("Starting... ({})", now()));
    }
    fn finish(&self, code: u8) -> ExitCode {
        self.stream().emit(
            2186,
            0,
            format_args!(
                "Finished in {} at ({})",
                run_time(self.0.started.elapsed(), self.stream().framed()),
                now()
            ),
        );
        ExitCode::from(code)
    }
    /// TLC's stop on the configuration, `id`, after what startup printed computing the
    /// constants and the warnings TLC printed then for the constant invariants it met first,
    /// `warned`
    fn startup(
        &self,
        id: u16,
        stop: &StopNotice<'_>,
        prints: &[&Vec<String>],
        warned: &[String],
    ) -> ExitCode {
        if !self.0.live().started() {
            self.preamble();
            let taken = self.0.take_user_files();
            if let Err(e) = taken.and_then(|()| self.0.write_user(prints)) {
                return self.write_fault(e);
            }
            self.start(&[], None);
            prints.iter().for_each(|p| self.print(p));
            if self.0.warn {
                for inv in warned {
                    self.constant_invariant(inv);
                }
            }
        }
        self.stream().emit(id, 1, stop.message);
        self.finish(stop.tag.kind().exit_code())
    }

    /// TLC's stop on a cfg file it could not read
    fn unread_config(&self, kind: ErrorKind, message: &str) -> ExitCode {
        self.preamble();
        if let Err(e) = self.0.take_user_files() {
            return self.write_fault(e);
        }
        self.opening(None);
        self.stream().emit(kind.tlc_code(), 1, message);
        let code = StopKind::Config.exit_code();
        if kind == ErrorKind::Unreadable {
            ExitCode::from(code)
        } else {
            self.finish(code)
        }
    }

    fn stopped(&self, stop: &StopNotice<'_>, prints: &[&Vec<String>]) -> ExitCode {
        let StopNotice {
            tag,
            message,
            hint,
            ref cause,
        } = *stop;
        let kind = tag.kind();
        // TLC generates no model, so this tells the stop from one of TLC's own errors
        let generation = (kind == StopKind::Generation).then_some(GENERATION_STOP_HINT);
        let live = self.0.live().started();
        if !live {
            self.preamble();
        }
        let taken = match kind {
            StopKind::Spec => self.0.take_user_files(),
            _ => Ok(()),
        };
        if let Err(e) = taken.and_then(|()| self.0.write_user(prints)) {
            return self.write_fault(e);
        }
        if self.0.simulation_seed.is_some() && kind != StopKind::Spec {
            self.start(&[], None);
        }
        prints.iter().for_each(|p| self.print(p));
        if kind == StopKind::Spec && !live {
            self.start(&[], None);
            // TLC raises SANY's rejection of the module it generates as its own assertion
            let (id, sep) = match cause {
                StopCause::GeneratedModule => (2171, ""),
                _ => (3002, "\n"),
            };
            self.stream().emit(
                id,
                1,
                format_args!("Parsing or semantic analysis failed.{sep}{message}"),
            );
        } else {
            let hints = hint.into_iter().chain(generation);
            let hints: String = hints.map(|hint| format!("\nhint: {hint}")).collect();
            self.stream()
                .emit(1000, 1, format_args!("{message}{hints}"));
        }
        self.finish_stop(tag, message)
    }

    fn write_fault(&self, e: io::Error) -> ExitCode {
        self.stream().emit(1000, 1, &e);
        self.finish_stop(StopTag::Reason(StopDisposition::Fault), &e.to_string())
    }

    fn finish_stop(&self, tag: StopTag, message: &str) -> ExitCode {
        let kind = tag.kind();
        // only the harness needs the stop identity that TLC message 1000 omits
        if kind.exit_code() == 1
            && std::env::var(warpspec_abi::stop::TLC_STOP_TAG_ENV).as_deref() == Ok("1")
        {
            eprintln!("{}: {message}", tag.as_wire());
        }
        self.finish(kind.exit_code())
    }

    /// A warning TLC prints through `MP.printWarning`, the first of which in a run TLC's plain
    /// output follows with how to turn warnings off
    fn warning(&self, id: u16, text: impl Display) {
        if self.stream().0 || self.0.warned.swap(true, Ordering::Relaxed) {
            self.stream().emit(id, 3, text);
        } else {
            self.stream().emit(
                id,
                3,
                format_args!("{text}\n(Use the -nowarning option to disable this warning.)"),
            );
        }
    }

    /// TLC's warning that the INVARIANT `inv` is a constant equal to TRUE, which it drops
    fn constant_invariant(&self, inv: &str) {
        self.warning(2149, format_args!("The invariant {inv} is a constant-level formula (i.e., it contains no variables, primes, or temporal operators) and evaluates to TRUE. To assert constant-level formulas in your spec, use ASSUME ConstInv. If you optionally want to give the assumption a name, write ASSUME YourAssumption == ConstInv instead. See https://explain.tlapl.us/assumptions-and-invariants for additional details."));
    }

    fn warnings(&self, messages: &CheckMessages) {
        let s = self.stream();
        if self.0.warn {
            for inv in &messages.constant_invariants {
                self.constant_invariant(inv);
            }
            for property in &messages.state_properties {
                self.warning(2255, format_args!("The formula {property} is a state-level formula, but it was used as a PROPERTY (or PROPERTIES), where a temporal formula is typically expected. State-level formulas used as PROPERTY or PROPERTIES are only checked in the initial state. To verify that the formula {property} holds in all states of every behavior, use INVARIANT {property} instead. Alternatively, applying the \"always\" temporal operator ([]) to the state-level formula {property} changes it into a temporal formula, asserting that {property} holds in all states of every behavior. See https://explain.tlapl.us/invariants-and-properties for additional details."));
            }
        }
        if let Some(n) = messages.temporal {
            s.emit(
                2212,
                0,
                format_args!("Implied-temporal checking--satisfiability problem has {n} branches."),
            );
        }
    }
}

/// How TLC ends its coverage statistics, which `CostModelCreator` words otherwise past the
/// first five minutes, counted in whole milliseconds
fn coverage_end(elapsed: Duration) -> (u16, &'static str) {
    if elapsed.as_millis() > 300_000 {
        (
            2777,
            "End of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled).",
        )
    } else {
        (2202, "End of statistics.")
    }
}

/// A run's time: in milliseconds under `-tool`, as TLC gives it there, and otherwise as TLC
/// prints it for people, `07s`, `01min 02s` or `01h 02min 03s`. TLC prints `00s` for a run
/// shorter than a second and leaves the seconds of one past an hour out
fn run_time(elapsed: Duration, tool: bool) -> String {
    let millis = elapsed.as_millis();
    if tool || millis < 1000 {
        return format!("{millis}ms");
    }
    let s = millis / 1000;
    match (s / 3600, s / 60 % 60, s % 60) {
        (0, 0, s) => format!("{s:02}s"),
        (0, m, s) => format!("{m:02}min {s:02}s"),
        (h, m, s) => format!("{h:02}h {m:02}min {s:02}s"),
    }
}

fn now() -> String {
    let (y, mo, d, h, mi, s) = civil(SystemTime::now());
    format!("{y:04}-{mo:02}-{d:02} {h:02}:{mi:02}:{s:02}")
}
/// The local date and time of `t`
#[cfg(unix)]
fn civil(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    let secs = t
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs()) as libc::time_t;
    // SAFETY: localtime_r writes only into `tm`, which outlives the call
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    if unsafe { libc::localtime_r(&secs, &mut tm) }.is_null() {
        return utc(t);
    }
    (
        i64::from(tm.tm_year) + 1900,
        (tm.tm_mon + 1) as u32,
        tm.tm_mday as u32,
        tm.tm_hour as u32,
        tm.tm_min as u32,
        tm.tm_sec as u32,
    )
}

/// The date and time of `t` in UTC, where no local time zone is at hand
#[cfg(not(unix))]
fn civil(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    utc(t)
}

/// The UTC date and time of `t` (Howard Hinnant's `civil_from_days`)
fn utc(t: SystemTime) -> (i64, u32, u32, u32, u32, u32) {
    let secs = t
        .duration_since(SystemTime::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs()) as i64;
    let (days, rem) = (secs.div_euclid(86_400), secs.rem_euclid(86_400));
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = yoe + era * 400 + i64::from(m <= 2);
    let (h, mi, s) = (rem / 3600, rem / 60 % 60, rem % 60);
    (y, m, d, h as u32, mi as u32, s as u32)
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_interp::ActionCoverage;

    #[test]
    fn prints_run_times_as_tlc() {
        for (millis, text) in [
            (205, "205ms"),
            (7_400, "07s"),
            (62_000, "01min 02s"),
            (3_723_000, "01h 02min 03s"),
            (90_000_000, "25h 00min 00s"),
        ] {
            let elapsed = Duration::from_millis(millis);
            assert_eq!(run_time(elapsed, false), text);
            assert_eq!(run_time(elapsed, true), format!("{millis}ms"));
        }
    }

    #[test]
    fn utc_dates_follow_the_calendar() {
        for (secs, date) in [
            (0, (1970, 1, 1, 0, 0, 0)),
            (951_782_400, (2000, 2, 29, 0, 0, 0)),
            (1_796_310_083, (2026, 12, 3, 15, 1, 23)),
        ] {
            assert_eq!(
                utc(SystemTime::UNIX_EPOCH + Duration::from_secs(secs)),
                date
            );
        }
    }

    /// `CostModelCreator` compares the run's whole milliseconds
    #[test]
    fn coverage_ends_with_tlcs_note_after_five_minutes() {
        let at = |micros| coverage_end(Duration::from_micros(micros));
        assert_eq!(at(300_000_999), (2202, "End of statistics."));
        assert_eq!(
            at(300_001_000),
            (
                2777,
                "End of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled)."
            )
        );
    }

    /// The milliseconds a child of the test below prints its coverage for
    const ELAPSED: &str = "WARPSPEC_TEST_COVERAGE_MILLISECONDS";

    /// TLC words the end of the coverage statistics otherwise once a run passes five minutes
    #[test]
    fn coverage_emits_code_2777_after_five_minutes() {
        if let Ok(elapsed) = std::env::var(ELAPSED) {
            Stream::new(true).coverage(
                &CoverageReport {
                    actions: vec![ActionCoverage {
                        action: "Init".into(),
                        name: "Init".into(),
                        location: None,
                        distinct: 1,
                        generated: 1,
                    }],
                    constraint_pruned: 0,
                },
                Duration::from_millis(elapsed.parse().unwrap()),
            );
            return;
        }
        let printed = |elapsed: &str| {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "--nocapture"])
                .arg("report::render::tlc::tests::coverage_emits_code_2777_after_five_minutes")
                .env(ELAPSED, elapsed)
                .output()
                .unwrap();
            assert!(out.status.success(), "{elapsed}: {out:?}");
            String::from_utf8(out.stdout).unwrap()
        };
        let short = "@!@!@STARTMSG 2202:0 @!@!@\nEnd of statistics.\n@!@!@ENDMSG 2202 @!@!@\n";
        let long = "@!@!@STARTMSG 2777:0 @!@!@\nEnd of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled).\n@!@!@ENDMSG 2777 @!@!@\n";
        for (elapsed, said, unsaid) in [("300000", short, long), ("300001", long, short)] {
            let text = printed(elapsed);
            assert!(text.contains("<Init>: 1:1"), "{elapsed}: {text}");
            assert!(text.contains(said), "{elapsed}: {text}");
            assert!(!text.contains(unsaid), "{elapsed}: {text}");
        }
    }
}
