//! TLC's message stream, emitted only after report finalization
use std::{
    fmt::Display,
    fs::File,
    io::Write,
    process::ExitCode,
    time::{Instant, SystemTime},
};
use warpspec_abi::stop::StopKind;
use warpspec_interp::{AfterAssigned, PropertyKind, Stats, Trace, Verdict, print_text};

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
    cfg: std::path::PathBuf,
    warn: bool,
    started: Instant,
}

pub(crate) struct Answer<'a> {
    pub verdict: &'a Verdict,
    pub stats: Option<&'a Stats>,
    pub trace: Option<&'a Trace>,
    pub prints: &'a [Vec<String>],
    pub post_prints: usize,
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
            cfg: request.cfg.clone(),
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
            format_args!("Running breadth-first search Model-Checking with {n} worker{plural}."),
        );
    }
    fn start(&self) {
        self.opening();
        let s = self.stream;
        s.emit(2220, 0, "Starting SANY...");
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
    fn prints(&self, prints: &[Vec<String>]) -> std::io::Result<()> {
        for p in prints {
            let text = print_text(p);
            if let Some(mut file) = self.user.as_ref() {
                writeln!(file, "{text}")?;
            } else {
                println!("{text}");
            }
        }
        Ok(())
    }
    pub(crate) fn stop(&self, kind: StopKind, message: &str, prints: &[Vec<String>]) -> ExitCode {
        if let Err(e) = self.prints(prints) {
            self.stream.emit(1000, 1, e);
            return ExitCode::FAILURE;
        }
        match kind {
            StopKind::Spec => {
                self.start();
                self.stream
                    .emit(3002, 1, "Parsing or semantic analysis failed.");
                if !self.stream.0 {
                    eprintln!("{message}");
                }
            }
            StopKind::Config => {
                self.opening();
                if !self.cfg.exists() {
                    self.stream.emit(5001,1,format_args!("TLC encountered the following error when trying to read the configuration file {}:\nFile not found.",self.cfg.display()));
                    return ExitCode::from(kind.exit_code());
                }
                self.stream.emit(5006, 1, message);
            }
            _ => self.stream.emit(1000, 1, message),
        }
        self.finish(kind.exit_code())
    }
    pub(crate) fn answer(&self, a: Answer<'_>) -> ExitCode {
        let s = self.stream;
        let Some(states) = States::parse(&a) else {
            return self.stop(StopKind::Runner, "cannot render the counterexample", &[]);
        };
        self.start();
        let (before, post) = a.prints.split_at(a.prints.len() - a.post_prints);
        if let Err(e) = self.prints(before) {
            return self.stop(StopKind::Runner, &e.to_string(), &[]);
        }
        let live = matches!(a.verdict, Verdict::LivenessViolated { .. });
        if live {
            s.emit(2212, 0, "Checking temporal properties.");
        }
        if self.warn
            && let Verdict::PropertyViolated {
                kind: PropertyKind::Initial,
                property,
            } = a.verdict
        {
            s.emit(2255,3,format_args!("The formula {property} is a state-level formula, but it was used as a PROPERTY (or PROPERTIES)."));
        }
        if !matches!(
            a.verdict,
            Verdict::Assumption { .. } | Verdict::SpecError { .. }
        ) {
            s.emit(2189, 0, "Computing initial states...");
        }
        if let Some(init) = a.stats.and_then(|stats| stats.init) {
            let n = init.distinct;
            if n == init.generated {
                let plural = if n == 1 { "" } else { "s" };
                s.emit(2190,0,format_args!("Finished computing initial states: {n} distinct state{plural} generated at {}.",now()));
            } else {
                s.emit(2191,0,format_args!("Finished computing initial states: {} states generated, with {n} of them distinct at {}.",init.generated,now()));
            }
        }
        let initial = a.stats.is_none();
        match a.verdict {
            Verdict::Passed => {
                if a.code == 0 {
                    s.emit(
                        2193,
                        0,
                        "Model checking completed. No error has been found.",
                    );
                }
            }
            Verdict::Assumption { .. } => s.emit(2104, 1, a.message),
            Verdict::Violated { invariant } if initial => {
                s.initial(2107, "Invariant", invariant, &states)
            }
            Verdict::Violated { .. } => s.emit(2110, 1, a.message),
            Verdict::Deadlock => s.emit(2114, 1, a.message),
            Verdict::PropertyViolated { kind, property } => match kind {
                PropertyKind::Initial => s.initial(2108, "Property", property, &states),
                PropertyKind::Action => s.emit(
                    2112,
                    1,
                    format_args!("Action property {property} is violated."),
                ),
                PropertyKind::SafetyTemporal => {
                    s.emit(2110, 1, format_args!("Invariant {property} is violated."))
                }
            },
            Verdict::LivenessViolated { property, lasso } => {
                if let Some(stats) = a.stats {
                    s.progress(stats);
                    s.emit(2192,0,format_args!("Checking temporal properties for the complete state space with {} total distinct states at ({})",stats.distinct,now()));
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
                    s.emit(2122, 4, format_args!("{}: <{action}>", lasso.stem + 1));
                }
                s.emit(
                    2267,
                    0,
                    format_args!("Finished checking temporal properties at {}", now()),
                );
            }
            Verdict::InvariantError { .. } => s.emit(2111, 1, a.message),
            Verdict::NextError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::SpecError { .. }
            | Verdict::InitError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::Continued(_) => s.emit(1000, 1, a.message),
        }
        if !initial && a.trace.is_some() {
            s.emit(2121, 1, "The behavior up to this point is:");
            s.states(&states);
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
            if a.code == 0 {
                s.emit(2268, 0, "Outdegree statistics are unavailable.");
            }
        }
        if let Err(e) = self.prints(post) {
            return self.stop(StopKind::Runner, &e.to_string(), &[]);
        }
        if a.code != 0 && matches!(a.verdict, Verdict::Passed) {
            s.emit(1000, 1, a.message);
        }
        self.finish(a.code)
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
