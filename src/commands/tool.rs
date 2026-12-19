//! TLC's message stream, emitted only after report finalization
use std::{
    fmt::Display,
    fs::File,
    io::Write,
    process::ExitCode,
    time::{Instant, SystemTime},
};
use warpspec_abi::{
    check_order::KeepCallStack,
    stop::StopKind,
    trace_recovery::{InvariantSite, TraceFailure},
};
use warpspec_interp::{
    AfterAssigned, PostconditionHeld, PropertyKind, Stats, Trace, Verdict, print_text,
};
use warpspec_interp::{
    CheckMessages, InitCount, InitStep, InvariantErrorAt, NextCause, Replay, SymmetryLiveness,
    TableauError, UnderSymmetry,
};
use warpspec_syntax::cfg::ErrorKind;
use warpspec_value::{ArithmeticFault, TlcError};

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
    stream.emit(
        1102,
        1,
        format_args!("{error}\nUsage: warpspec tlc [-help] [-option] inputfile"),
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

pub(crate) struct Answer<'a> {
    pub verdict: &'a Verdict,
    pub stats: Option<&'a Stats>,
    pub trace: Option<&'a Trace>,
    pub prints: &'a [Vec<String>],
    pub post_prints: usize,
    pub post_failure: Option<&'a PostconditionHeld>,
    pub replay_prints: &'a [Vec<String>],
    pub startup_prints: usize,
    pub init: Option<InitCount>,
    pub messages: &'a CheckMessages,
    pub notes: &'a [String],
    pub under_symmetry: Option<&'a UnderSymmetry>,
    pub message: &'a str,
    pub code: u8,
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

    pub(crate) fn missing_next(&self, message: &str) -> ExitCode {
        self.start(&[]);
        self.stream.emit(2232, 1, message);
        self.finish(StopKind::Config.exit_code())
    }

    pub(crate) fn config_error(&self, kind: ErrorKind, message: &str) -> ExitCode {
        self.opening();
        self.stream.emit(kind.tlc_code(), 1, message);
        ExitCode::from(StopKind::Config.exit_code())
    }

    pub(crate) fn stop(&self, kind: StopKind, message: &str, prints: &[Vec<String>]) -> ExitCode {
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
            StopKind::Config => {
                self.start(&[]);
                self.stream.emit(5002, 1, message);
            }
            _ => self.stream.emit(1000, 1, message),
        }
        self.finish(kind.exit_code())
    }

    pub(crate) fn answer(&self, a: Answer<'_>) -> ExitCode {
        let s = self.stream;
        let (before, post) = a.prints.split_at(a.prints.len() - a.post_prints);
        let (startup, rest) = before.split_at(a.startup_prints);
        let Some(states) = States::parse(&a) else {
            return self.stop(
                StopKind::Runner,
                "cannot render the counterexample",
                startup,
            );
        };
        // a failed user log must not leave a successful result on stdout
        if let Err(e) = self.write_user(a.prints.iter().chain(a.replay_prints)) {
            s.emit(1000, 1, e);
            return self.finish(1);
        }
        self.start(a.notes);
        if self.warn {
            if self.orbits && a.under_symmetry.is_some_and(|s| s.tableau.is_empty()) {
                s.emit(2279, 3, "Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations of the stated liveness properties. Please check liveness without symmetry defined.");
            }
            for property in &a.messages.state_properties {
                s.emit(2255,3,format_args!("The formula {property} is a state-level formula, but it was used as a PROPERTY (or PROPERTIES), where a temporal formula is typically expected. State-level formulas used as PROPERTY or PROPERTIES are only checked in the initial state. To verify that the formula {property} holds in all states of every behavior, use INVARIANT {property} instead. Alternatively, applying the \"always\" temporal operator ([]) to the state-level formula {property} changes it into a temporal formula, asserting that {property} holds in all states of every behavior. See https://explain.tlapl.us/invariants-and-properties for additional details."));
            }
        }
        if let Some(n) = a.messages.temporal {
            s.emit(
                2212,
                0,
                format_args!("Implied-temporal checking--satisfiability problem has {n} branches."),
            );
        }
        self.prints(startup);
        let fault = a.messages.exception.as_ref();
        match a.verdict {
            Verdict::Assumption { .. } => {
                if let Some(f) = fault {
                    s.nested(2105, "Evaluating assumption failed.\n", fault_code(f), f);
                } else {
                    s.emit(2104, 1, a.message);
                }
                return self.finish(a.code);
            }
            Verdict::SpecError { .. } | Verdict::Continued(_) => {
                s.emit(1000, 1, a.message);
                return self.finish(a.code);
            }
            Verdict::TemporalError { failure, .. } => {
                s.tableau(failure);
                return self.finish(a.code);
            }
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Violated { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::NextError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::InitError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::LivenessError { .. } => s.emit(2189, 0, "Computing initial states..."),
        }
        let (initial, search) = rest.split_at(
            a.messages
                .init_end
                .map_or(rest.len(), |end| end - a.startup_prints),
        );
        self.prints(initial);
        if let Some(init) = a.init {
            s.init(init);
        }
        self.prints(search);
        let failure = a.trace.and_then(Trace::failure);
        let mut stack = None;
        let tail;
        match a.verdict {
            Verdict::Passed => {
                if let (Some(_), Some(stats)) = (a.messages.temporal, a.stats) {
                    s.live(stats);
                    s.live_done();
                }
                self.prints(post);
                if a.code == 0 {
                    s.emit(
                        2193,
                        0,
                        "Model checking completed. No error has been found.",
                    );
                    tail = Tail::Success;
                } else {
                    let code = match a.post_failure {
                        Some(PostconditionHeld::False) => 2404,
                        Some(PostconditionHeld::Failed { .. }) => 2405,
                        _ => 1000,
                    };
                    s.emit(code, 1, a.message);
                    tail = Tail::PostError;
                }
            }
            Verdict::NoNextAction => {
                s.emit(2115, 1, a.message);
                return self.finish(a.code);
            }
            Verdict::Violated { invariant }
                if failure == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
            {
                tail = Tail::Initial;
                s.initial(2107, "Invariant", invariant, &states)
            }
            Verdict::Violated { .. } => {
                s.emit(2110, 1, a.message);
                tail = Tail::Behavior { outdegree: false };
            }
            Verdict::Deadlock => {
                s.emit(2114, 1, a.message);
                tail = Tail::Behavior { outdegree: false };
            }
            Verdict::PropertyViolated { kind, property } => match kind {
                PropertyKind::Initial => {
                    tail = Tail::Initial;
                    s.initial(2108, "Property", property, &states)
                }
                PropertyKind::Action => {
                    s.emit(
                        2112,
                        1,
                        format_args!("Action property {property} is violated."),
                    );
                    tail = Tail::Behavior { outdegree: false };
                }
                PropertyKind::SafetyTemporal => {
                    s.emit(2110, 1, format_args!("Invariant {property} is violated."));
                    tail = Tail::Behavior { outdegree: false };
                }
            },
            Verdict::LivenessViolated { property, lasso } => {
                if let Some(stats) = a.stats {
                    s.live(stats);
                }
                s.emit(
                    2116,
                    1,
                    format_args!("Temporal property {property} was violated.\n"),
                );
                s.emit(
                    2264,
                    1,
                    "The following behavior constitutes a counter-example:\n",
                );
                s.states(&states);
                if lasso.cycle == 1 {
                    s.emit(2218, 4, format_args!("{}: Stuttering", lasso.stem + 2));
                } else if let Some(action) = lasso.json["back_to"]["action"].as_str() {
                    s.emit(
                        2122,
                        4,
                        format_args!("{}: Back to state: <{action}>\n", lasso.stem + 1),
                    );
                }
                tail = Tail::Lasso;
            }
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Successor(replay),
                ..
            } => {
                s.emit(
                    2111,
                    1,
                    format_args!("Evaluating invariant {invariant} failed.\n{}", a.message),
                );
                tail = Tail::Behavior {
                    outdegree: *replay == Replay::Quiet,
                };
            }
            Verdict::NextError {
                cause,
                keep_call_stack,
                ..
            }
            | Verdict::ActionPropertyError {
                cause,
                keep_call_stack,
                ..
            } => {
                let code = fault.map_or_else(|| next_code(*cause), fault_code);
                if let Verdict::ActionPropertyError { property, .. } = a.verdict {
                    s.nested(
                        2113,
                        &format!("Evaluating action property {property} failed.\n"),
                        code,
                        a.message,
                    );
                } else {
                    s.emit(code, 1, a.message);
                }
                tail = Tail::Behavior { outdegree: false };
                if *keep_call_stack == KeepCallStack::Kept && *cause != NextCause::Incomplete {
                    stack = Some(if code == 1000 { 2147 } else { 2103 });
                }
            }
            Verdict::InitError {
                at: InitStep::Incomplete,
                ..
            } => {
                tail = Tail::Initial;
                s.emit(2102, 1, a.message)
            }
            Verdict::InitError {
                at: InitStep::Unprintable,
                ..
            } => {
                tail = Tail::Initial;
                s.emit(1000, 1, a.message)
            }
            Verdict::InitError { .. }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                ..
            }
            | Verdict::InitPropertyError { .. } => {
                if let Some(f) = fault {
                    s.nested(1000, "", fault_code(f), f);
                } else {
                    s.emit(1000, 1, a.message);
                }
                tail = Tail::Initial;
                stack = Some(2103);
            }
            Verdict::InitTemporalError { undefined, .. } => {
                tail = Tail::Initial;
                s.emit(if *undefined { 2280 } else { 1000 }, 1, a.message)
            }
            Verdict::LivenessError { atom, raised } => {
                s.emit(
                    if *raised == warpspec_abi::RaisedKind::Assert {
                        2132
                    } else {
                        1000
                    },
                    1,
                    format_args!("Evaluating temporal predicate {atom} failed."),
                );
                tail = Tail::Behavior { outdegree: false };
            }
            Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::Continued(_) => unreachable!("startup returned before Init"),
        }
        match tail {
            Tail::Behavior { .. } => {
                if a.trace.is_some() {
                    s.emit(2121, 1, "The behavior up to this point is:");
                    s.states(&states);
                }
                self.prints(post);
            }
            Tail::Lasso => {
                self.prints(post);
                s.live_done();
            }
            Tail::Initial => self.prints(post),
            Tail::Success | Tail::PostError => {}
        }
        self.prints(a.replay_prints);
        if let Some(code) = stack {
            s.emit(
                code,
                1,
                if code == 2147 {
                    "TLC was unable to fingerprint."
                } else {
                    "The error occurred when TLC was evaluating the nested expressions."
                },
            );
        }
        if let Some(stats) = a.stats {
            s.progress(stats);
            s.emit(2199, 0, totals(stats));
            s.emit(
                2194,
                0,
                format_args!(
                    "The depth of the complete state graph search is {}.",
                    stats.depth
                ),
            );
            if matches!(tail, Tail::Success | Tail::Behavior { outdegree: true })
                && stats.distinct > 0
            {
                s.emit(2268, 0, "Outdegree statistics are unavailable.");
            }
        }
        self.finish(a.code)
    }
}

// TLC runs the finalizer after a counterexample but before announcing success
enum Tail {
    Initial,
    Behavior { outdegree: bool },
    Lasso,
    Success,
    PostError,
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

fn next_code(cause: NextCause) -> u16 {
    match cause {
        NextCause::Assert | NextCause::ConstraintAssert(_) => 2132,
        NextCause::Overflow | NextCause::ConstraintOverflow(_) => 2178,
        NextCause::Incomplete => 2109,
        NextCause::Eval
        | NextCause::ConstraintEval(_)
        | NextCause::ConstraintNotBoolean(_)
        | NextCause::Composed
        | NextCause::Module
        | NextCause::ConstraintModule(_) => 1000,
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
    fn tableau(self, failure: &TableauError) {
        let code = match failure {
            TableauError::NotBoolean(_) => 2215,
            TableauError::ActionForm => 2214,
            TableauError::StackOverflow => 1005,
            TableauError::CannotHandleFormula(_) => 2213,
            TableauError::Eval(_) => 1000,
            TableauError::DivisionByZero => return self.nested(1000, "TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a tlc2.tool.EvalException\n: ",2179,failure),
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
    fn states(self, states: &States) {
        for State {
            number,
            action,
            variables,
        } in &states.0
        {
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
    fn parse(answer: &Answer<'a>) -> Option<Self> {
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
        if let Verdict::LivenessViolated { lasso, .. } = answer.verdict {
            extend(&lasso.json["stem"])?;
            extend(&lasso.json["cycle"])?;
        } else if let Some(t) = answer.trace {
            extend(&t.json["trace"])?;
        }
        if rows.is_empty()
            && matches!(
                answer.verdict,
                Verdict::Violated { .. }
                    | Verdict::PropertyViolated { .. }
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
