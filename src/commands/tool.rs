//! TLC's message stream, emitted only after report finalization
use crate::report::{Answer, Resolved};
use std::{
    fmt::Display,
    fs::File,
    io::Write,
    process::ExitCode,
    time::{Instant, SystemTime},
};
use warpspec_abi::{
    check_order::KeepCallStack,
    finalization::OutputEvent,
    stop::StopKind,
    trace_recovery::{InvariantSite, TraceFailure},
};
use warpspec_interp::{
    AfterAssigned, CheckError, Lasso, PostconditionHeld, PostconditionOutcome, PropertyKind, Stats,
    Trace, Verdict, print_text,
};
use warpspec_interp::{
    CheckMessages, InitCount, InitStep, InvariantErrorAt, Replay, SymmetryLiveness, TableauError,
    UnderSymmetry,
};
use warpspec_syntax::cfg::ErrorKind;
use warpspec_value::{ArithmeticFault, TlcError, TlcException};

#[derive(Clone, Copy)]
struct Stream(bool);
impl Stream {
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
}

pub(super) fn bad_command(tool: bool, error: &super::ArgError) -> ExitCode {
    let stream = Stream(tool);
    stream.version();
    let prefix = if tool { "Error: " } else { "" };
    stream.emit(
        1102,
        1,
        format_args!("{prefix}{error}\nUsage: warpspec tlc [-help] [-option] inputfile"),
    );
    ExitCode::FAILURE
}

pub(crate) struct Printer {
    stream: Stream,
    user: Option<File>,
    workers: u32,
    orbits: bool,
    warn: bool,
    started: Instant,
}

impl Printer {
    pub(super) fn new(
        tool: bool,
        user: Option<File>,
        request: &crate::request::Request,
        warnings: Vec<(String, &'static str)>,
    ) -> Self {
        let opts = &request.options;
        let stream = Stream(tool);
        stream.version();
        let warn = opts.after_assigned != AfterAssigned::Walk;
        if warn {
            for (flag, why) in warnings {
                stream.emit(1000, 3, format_args!("{flag} is ignored: {why}"));
            }
        }
        Self {
            stream,
            user,
            workers: opts.workers,
            orbits: opts.symmetry_liveness == SymmetryLiveness::Orbits,
            warn,
            started: Instant::now(),
        }
    }
    fn opening(&self) {
        let s = self.stream;
        let n = self.workers;
        let plural = if n == 1 { "" } else { "s" };
        s.emit(
            2187,
            0,
            format_args!(
                "Running breadth-first search Model-Checking with {n} worker{plural} on the CPU."
            ),
        );
    }
    fn start(&self, notes: &[String]) {
        self.opening();
        let s = self.stream;
        s.emit(2220, 0, "Starting SANY...");
        for note in notes {
            s.emit(1000, 3, note);
        }
        s.emit(2219, 0, "SANY finished.");
        s.emit(2185, 0, format_args!("Starting... ({})", now()));
    }
    fn finish(&self, code: u8) -> ExitCode {
        self.stream.emit(
            2186,
            0,
            format_args!(
                "Finished in {}ms at ({})",
                self.started.elapsed().as_millis(),
                now()
            ),
        );
        ExitCode::from(code)
    }
    fn write_user<'a>(
        &self,
        prints: impl IntoIterator<Item = &'a Vec<String>>,
    ) -> std::io::Result<()> {
        if let Some(mut file) = self.user.as_ref() {
            for p in prints {
                writeln!(file, "{}", print_text(p))?;
            }
            file.flush()?;
        }
        Ok(())
    }

    fn prints(&self, prints: &[Vec<String>]) {
        if self.user.is_none() {
            for p in prints {
                println!("{}", print_text(p));
            }
        }
    }

    pub(crate) fn configuration(&self, id: u16, message: &str, prints: &[Vec<String>]) -> ExitCode {
        if let Err(e) = self.write_user(prints) {
            self.stream.emit(1000, 1, e);
            return self.finish(1);
        }
        self.start(&[]);
        self.prints(prints);
        self.stream.emit(id, 1, message);
        self.finish(StopKind::Config.exit_code())
    }

    pub(crate) fn config_error(&self, kind: ErrorKind, message: &str) -> ExitCode {
        self.opening();
        self.stream.emit(kind.tlc_code(), 1, message);
        let code = StopKind::Config.exit_code();
        if kind == ErrorKind::Unreadable {
            ExitCode::from(code)
        } else {
            self.finish(code)
        }
    }

    pub(crate) fn stop(&self, kind: StopKind, message: &str, prints: &[Vec<String>]) -> ExitCode {
        if kind == StopKind::Config {
            return self.configuration(5002, message, prints);
        }
        if let Err(e) = self.write_user(prints) {
            self.stream.emit(1000, 1, e);
            return self.finish(1);
        }
        self.prints(prints);
        match kind {
            StopKind::Spec => {
                self.start(&[]);
                self.stream.emit(
                    3002,
                    1,
                    format_args!("Parsing or semantic analysis failed.\n{message}"),
                );
            }

            _ => self.stream.emit(1000, 1, message),
        }
        self.finish(kind.exit_code())
    }

    pub(crate) fn answer(&self, resolved: &Resolved<'_>) -> ExitCode {
        let a = resolved.answer;
        let s = self.stream;
        let (messages, symmetry, startup, diagnostic) = match a {
            Answer::Settled(r) => (
                &r.messages,
                r.under_symmetry.as_ref(),
                r.prints.as_slice(),
                &[][..],
            ),
            Answer::Finished(r) => {
                let prints = r.report.print_groups();
                (
                    &r.report.messages,
                    r.report.under_symmetry.as_ref(),
                    prints.startup,
                    prints.diagnostic,
                )
            }
        };
        let Some(states) = States::parse(a) else {
            return self.stop(
                StopKind::Runner,
                "cannot render the counterexample",
                startup,
            );
        };
        if let Err(e) = self.write_user(a.prints().chain(diagnostic)) {
            s.emit(1000, 1, e);
            return self.finish(1);
        }
        self.start(&resolved.warnings);
        self.warnings(messages, symmetry);
        self.prints(startup);
        let Answer::Finished(r) = a else {
            s.header(resolved, &states, None);
            return self.finish(resolved.code);
        };
        let report = &r.report;
        let groups = report.print_groups();
        s.emit(2189, 0, "Computing initial states...");
        self.prints(groups.initial);
        if let Some(init) = report.stats.init {
            s.init(init);
        }
        self.prints(groups.search);
        let trace = report.trace.as_ref();
        let verdict = &report.verdict;
        let temporal = messages.temporal.is_some()
            && matches!(verdict, Verdict::Passed | Verdict::LivenessViolated { .. });
        if temporal {
            s.live(&report.stats);
            if matches!(verdict, Verdict::Passed) {
                s.live_done();
            }
        }
        let mut rows = states.0.iter().peekable();
        let mut checks = [].iter();
        for event in a.events() {
            match event {
                OutputEvent::Header => s.header(resolved, &states, trace),
                OutputEvent::Behavior => match trace.and_then(Trace::failure) {
                    Some(TraceFailure::Liveness) => s.counterexample(),
                    _ => s.emit(2121, 1, "The behavior up to this point is:"),
                },
                OutputEvent::Print(values) => self.prints(std::slice::from_ref(values)),
                OutputEvent::Row => {
                    let row = rows.next().expect("recorded display row");
                    if !matches!(
                        trace.and_then(Trace::failure),
                        Some(
                            TraceFailure::Invariant(InvariantSite::InitialState)
                                | TraceFailure::InitialProperty
                        )
                    ) {
                        s.state(row, messages.diagnostic_action.as_deref());
                    }
                    if rows.peek().is_none()
                        && let Verdict::LivenessViolated { lasso, .. } = verdict
                    {
                        s.close_loop(lasso);
                    }
                }
                OutputEvent::Interrupted => {
                    if let Some(error) = trace
                        .and_then(|t| t.recovery.as_ref())
                        .and_then(|r| r.rebuild_error.as_ref())
                    {
                        s.unexpected(fault_code(error), error);
                    } else {
                        s.emit(1000, 1, "TLC could not recover the next state.");
                    }
                }
                OutputEvent::Checking => checks = a.checks().iter(),
                OutputEvent::Checked => s.checked(checks.next().expect("recorded check outcome")),
            }
        }
        if let Some(why) = resolved.resolution_error() {
            s.emit(1000, 1, why);
        }
        if matches!(verdict, Verdict::LivenessViolated { .. }) {
            s.live_done();
        }
        if resolved.code == 0 {
            s.emit(
                2193,
                0,
                "Model checking completed. No error has been found.",
            );
        }
        self.prints(diagnostic);
        s.stack(verdict, &messages.stack);
        if let Some(stats) = &resolved.stats {
            if s.0 {
                s.progress(stats);
            }
            s.emit(2199, 0, totals(stats));
            s.emit(
                2194,
                0,
                format_args!(
                    "The depth of the complete state graph search is {}.",
                    stats.depth
                ),
            );
            if stats.distinct > 0
                && (resolved.code == 0
                    || matches!(
                        verdict,
                        Verdict::LivenessError { .. }
                            | Verdict::InvariantError {
                                at: InvariantErrorAt::Successor(Replay::Quiet),
                                ..
                            }
                    ))
            {
                s.emit(2268, 0, "Outdegree statistics are unavailable.");
            }
        }
        self.finish(resolved.code)
    }

    fn warnings(&self, messages: &CheckMessages, symmetry: Option<&UnderSymmetry>) {
        let s = self.stream;
        if self.warn {
            if self.orbits && symmetry.is_some_and(|s| s.tableau.is_empty()) {
                s.emit(2279, 3, "Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations of the stated liveness properties. Please check liveness without symmetry defined.");
            }
            for inv in &messages.constant_invariants {
                s.emit(2149, 3, format_args!("The invariant {inv} is a constant-level formula (i.e., it contains no variables, primes, or temporal operators) and evaluates to TRUE. To assert constant-level formulas in your spec, use ASSUME ConstInv. If you optionally want to give the assumption a name, write ASSUME YourAssumption == ConstInv instead. See https://explain.tlapl.us/assumptions-and-invariants for additional details."));
            }
            for property in &messages.state_properties {
                s.emit(2255,3,format_args!("The formula {property} is a state-level formula, but it was used as a PROPERTY (or PROPERTIES), where a temporal formula is typically expected. State-level formulas used as PROPERTY or PROPERTIES are only checked in the initial state. To verify that the formula {property} holds in all states of every behavior, use INVARIANT {property} instead. Alternatively, applying the \"always\" temporal operator ([]) to the state-level formula {property} changes it into a temporal formula, asserting that {property} holds in all states of every behavior. See https://explain.tlapl.us/invariants-and-properties for additional details."));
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

impl Stream {
    fn header(self, resolved: &Resolved<'_>, states: &States, trace: Option<&Trace>) {
        let message = &resolved.message;
        match resolved.answer.verdict() {
            Verdict::Assumption {
                error: Some((expression, error)),
                ..
            } => self.nested(
                2105,
                &format!("Evaluating assumption {expression} failed.\n"),
                check_code(error),
                error,
            ),
            Verdict::Assumption { error: None, .. } => self.emit(2104, 1, message),
            Verdict::SpecError { .. } => self.emit(1000, 1, message),
            Verdict::TemporalError { failure, .. } => self.tableau(failure),
            Verdict::NoNextAction => self.emit(2115, 1, message),
            Verdict::Violated { invariant }
                if trace.and_then(Trace::failure)
                    == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
            {
                self.initial(2107, "Invariant", invariant, states)
            }
            Verdict::Violated { .. } => self.emit(2110, 1, message),
            Verdict::Deadlock => self.emit(2114, 1, message),
            Verdict::PropertyViolated { kind, property } => match kind {
                PropertyKind::Initial => self.initial(2108, "Property", property, states),
                PropertyKind::Action => self.emit(
                    2112,
                    1,
                    format_args!("Action property {property} is violated."),
                ),
                PropertyKind::SafetyTemporal => self.temporal_property(property),
            },
            Verdict::LivenessViolated { property, .. } => {
                self.temporal_property(property);
                self.counterexample();
            }
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Successor(_),
                message,
            } => self.nested(
                2111,
                &format!("Evaluating invariant {invariant} failed.\n"),
                check_code(message),
                message,
            ),
            Verdict::ActionPropertyError {
                property, message, ..
            } => self.nested(
                2113,
                &format!("Evaluating action property {property} failed.\n"),
                check_code(message),
                message,
            ),
            Verdict::NextError { message, .. } => match message {
                CheckError::NonBoolean(_)
                | CheckError::Raised(TlcError::Eval(_) | TlcError::Sourced(_)) => self
                    .unexpected_exception(
                        "java.lang.RuntimeException",
                        check_code(message),
                        message,
                    ),
                _ => self.emit(check_code(message), 1, message),
            },
            Verdict::InitError {
                at: InitStep::Incomplete,
                ..
            } => {
                let state = &states.0[0].variables;
                self.emit(
                    2102,
                    1,
                    format_args!("{message}\nWhile working on the initial state:\n{state}\n"),
                );
            }
            Verdict::InitError { message, .. }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                message,
                ..
            }
            | Verdict::InitPropertyError { message, .. } => {
                self.nested(1000, "", check_code(message), message)
            }
            Verdict::InitTemporalError { error, .. } => match error {
                TlcError::Undefined(_) => self.emit(fault_code(error), 1, error),
                _ => self.nested(1000, "", fault_code(error), error),
            },
            Verdict::LivenessError { error, stacked, .. } => {
                if *stacked {
                    self.emit(
                        2103,
                        1,
                        "The error occurred when TLC was evaluating the nested expressions.",
                    );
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
            Verdict::Passed | Verdict::Continued(_) => unreachable!("no failure header"),
        }
    }

    fn temporal_property(self, property: &str) {
        self.emit(
            2116,
            1,
            format_args!("Temporal property {property} was violated.\n"),
        );
    }

    fn counterexample(self) {
        self.emit(
            2264,
            1,
            "The following behavior constitutes a counter-example:\n",
        );
    }

    fn stack(self, verdict: &Verdict, positions: &[String]) {
        let stack = || {
            positions
                .iter()
                .enumerate()
                .map(|(i, at)| format!("{i}. {at}\n"))
                .collect::<String>()
        };
        match verdict {
            Verdict::NextError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            }
            | Verdict::ActionPropertyError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            } => match message.exception() {
                None => return,
                Some(TlcException::Fingerprint) => {
                    return self.emit(2147, 1, format_args!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n{}\n\nReason:\n{message}", stack()));
                }
                Some(TlcException::Runtime) if matches!(message, CheckError::NonBoolean(_)) =>
                    return self.emit(2103, 1, "The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n    The error call stack is empty.\n"),
                Some(TlcException::Runtime | TlcException::Eval) => {}
            },
            Verdict::InitError {
                at: InitStep::Predicate | InitStep::State(_),
                ..
            }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                ..
            }
            | Verdict::InitPropertyError { .. } => {}
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Deadlock
            | Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::Continued(_)
            | Verdict::InvariantError { .. }
            | Verdict::InitError { .. }
            | Verdict::NextError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitTemporalError { .. } => return,
        }
        if positions.is_empty() {
            self.emit(
                2103,
                1,
                "The error occurred when TLC was evaluating the nested expressions.",
            );
        } else {
            self.emit(2103, 1, format_args!("The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{}\n", stack()));
        }
    }

    fn checked(self, p: &PostconditionOutcome) {
        match &p.held {
            PostconditionHeld::True => {}
            PostconditionHeld::False => self.emit(
                2404,
                1,
                format_args!("Postcondition {} at {} is false.", p.name, p.at),
            ),
            PostconditionHeld::Failed { message, .. } => self.nested(
                2405,
                &format!("Evaluating postcondition {} at {} failed.\n", p.name, p.at),
                check_code(message),
                message,
            ),
            PostconditionHeld::Refused(_) => unreachable!("refusal stopped publication"),
        }
    }
    fn close_loop(self, lasso: &Lasso) {
        if lasso.cycle == 1 {
            self.emit(2218, 4, format_args!("{}: Stuttering", lasso.stem + 2));
        } else if let Some(action) = lasso.json["back_to"]["action"].as_str() {
            if self.0 {
                self.emit(
                    2122,
                    4,
                    format_args!("{}: Back to state: <{action}>\n", lasso.stem + 1),
                );
            } else {
                println!("Back to state {}: <{action}>\n", lasso.stem + 1);
            }
        }
    }
}

fn check_code(message: &CheckError) -> u16 {
    match message {
        CheckError::Raised(error) => fault_code(error),
        CheckError::EmptySequence(_) => 2184,
        CheckError::Incomplete(_) => 2109,
        CheckError::NonBoolean(_) => 2215,
        CheckError::Unprintable(_) => 1000,
    }
}
fn fault_code(f: &TlcError) -> u16 {
    match f {
        TlcError::Assert(_) => 2132,
        TlcError::Arithmetic(ArithmeticFault::DivisionByZero, _) => 2179,
        TlcError::Arithmetic(ArithmeticFault::InvalidModulo, _) => 2169,
        TlcError::Arithmetic(ArithmeticFault::InvalidPower, _) => 2180,
        TlcError::Overflow(_) => 2178,
        TlcError::Undefined(_) => 2280,
        TlcError::Eval(_) | TlcError::Method(_) | TlcError::Sourced(_) | TlcError::Module(_) => {
            1000
        }
    }
}

impl Stream {
    fn nested(self, id: u16, prefix: &str, code: u16, message: impl Display) {
        if self.0 && code != 1000 {
            self.emit(
                id,
                1,
                format_args!(
                    "{prefix}@!@!@STARTMSG {code}:0 @!@!@\n{message}\n@!@!@ENDMSG {code} @!@!@"
                ),
            );
        } else {
            self.emit(id, 1, format_args!("{prefix}{message}"));
        }
    }
    fn unexpected(self, code: u16, error: impl Display) {
        self.unexpected_exception("tlc2.tool.EvalException", code, error);
    }
    fn unexpected_exception(self, class: &str, code: u16, error: impl Display) {
        self.nested(1000,&format!("TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {class}\n: "),code,error);
    }
    fn tableau(self, failure: &TableauError) {
        let code = match failure {
            TableauError::NotBoolean(_) => 2215,
            TableauError::ActionForm => 2214,
            TableauError::StackOverflow => 1005,
            TableauError::CannotHandleFormula(_) => 2213,
            TableauError::Eval(_) => 1000,
            TableauError::DivisionByZero => return self.unexpected(2179, failure),
        };
        self.emit(code, 1, failure);
    }
    fn live(self, stats: &Stats) {
        self.progress(stats);
        self.emit(2192,0,format_args!("Checking temporal properties for the complete state space with {} total distinct states at ({})",stats.distinct,now()));
    }
    fn live_done(self) {
        self.emit(
            2267,
            0,
            format_args!("Finished checking temporal properties at {}", now()),
        );
    }
    fn init(self, init: InitCount) {
        let n = init.distinct;
        if n == init.generated {
            let plural = if n == 1 { "" } else { "s" };
            self.emit(2190,0,format_args!("Finished computing initial states: {n} distinct state{plural} generated at {}.",now()));
        } else {
            self.emit(2191,0,format_args!("Finished computing initial states: {} states generated, with {n} of them distinct at {}.",init.generated,now()));
        }
    }
}
fn totals(s: &Stats) -> String {
    format!(
        "{} states generated, {} distinct states found, {} states left on queue.",
        s.generated, s.distinct, s.queue
    )
}
impl Stream {
    fn progress(self, s: &Stats) {
        self.emit(
            2200,
            0,
            format_args!("Progress({}) at {}: {}", s.depth, now(), totals(s)),
        );
    }
    fn initial(self, id: u16, kind: &str, name: &str, states: &States) {
        let Some(row) = states.0.first() else {
            return;
        };
        self.emit(
            id,
            1,
            format_args!(
                "{kind} {name} is violated by the initial state:\n{}\n",
                row.variables
            ),
        );
    }
    fn state(
        self,
        State {
            number,
            action,
            variables,
        }: &State,
        source: Option<&(String, String)>,
    ) {
        if let Some((name, at)) = source
            && action == name
        {
            self.emit(
                2217,
                4,
                format_args!("{number}: <{action} {at}>\n{variables}\n"),
            );
        } else {
            self.emit(2217, 4, format_args!("{number}: <{action}>\n{variables}\n"));
        }
    }
}

struct State<'a> {
    number: u64,
    action: &'a str,
    variables: String,
}
struct States<'a>(Vec<State<'a>>);
impl<'a> States<'a> {
    // read structured rows, never state boundaries inferred from user text
    fn parse(answer: &'a Answer) -> Option<Self> {
        let mut rows = Vec::new();
        let mut extend = |value: &'a serde_json::Value| {
            for row in value.as_array()? {
                let number = row["state"].as_u64()?;
                let action = row.get("call").unwrap_or(&row["action"]).as_str()?;
                let vars = row["tla"].as_object()?;
                let prefix = if vars.len() > 1 { "/\\ " } else { "" };
                let variables = vars
                    .iter()
                    .map(|(k, v)| Some(format!("{prefix}{k} = {}", v.as_str()?)))
                    .collect::<Option<Vec<_>>>()?
                    .join("\n");
                rows.push(State {
                    number,
                    action,
                    variables,
                });
            }
            Some(())
        };
        if let Verdict::LivenessViolated { lasso, .. } = answer.verdict() {
            extend(&lasso.json["stem"])?;
            extend(&lasso.json["cycle"])?;
        } else if let Answer::Finished(r) = answer
            && let Some(t) = &r.report.trace
        {
            extend(&t.json["trace"])?;
        }
        if rows.is_empty()
            && matches!(
                answer.verdict(),
                Verdict::Violated { .. }
                    | Verdict::PropertyViolated { .. }
                    | Verdict::InitError {
                        at: InitStep::Incomplete,
                        ..
                    }
                    | Verdict::Deadlock
                    | Verdict::LivenessViolated { .. }
            )
        {
            return None;
        }
        Some(Self(rows))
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
