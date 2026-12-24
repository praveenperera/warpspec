//! TLC's message stream, emitted only after report finalization
use crate::progress::{Cadence, Render, Search, Tick, grouped};
use crate::report::{Answer, Diff, Resolved, false_check, init_replay};
use std::{
    fmt::Display,
    fs::File,
    io::{self, Seek, SeekFrom, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    sync::{
        Arc, Mutex, OnceLock, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant, SystemTime},
};
use warpspec_abi::{
    check_order::KeepCallStack,
    finalization::{CheckKind, OutputEvent},
    stop::StopKind,
    trace_recovery::{InvariantSite, TraceFailure},
    wire::{StopDisposition, StopTag},
};
use warpspec_host::progress::Snapshot;
use warpspec_interp::{
    AfterAssigned, CheckError, ContinueKind as K, ContinueRaise, DiagnosticStack,
    EvaluationDiagnostic, InitDiagnostic, InitialContext, Lasso, PostconditionHeld,
    PostconditionOutcome, PropertyKind, Stats, Trace, Verdict, print_text,
};
use warpspec_interp::{
    CheckMessages, CoverageReport, InitCount, InitReported, InitStep, InvariantErrorAt, Replay,
    TableauError,
};
use warpspec_syntax::cfg::ErrorKind;
use warpspec_value::{TlcError, TlcException};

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

/// The `-userFile`s a command names, in order: TLC creates each and prints to the last
pub(crate) struct UserFiles {
    pub(crate) earlier: Vec<PathBuf>,
    pub(crate) last: PathBuf,
}

/// The `-userFile`s once opened. TLC empties each as it creates it, which waits here until the
/// check answers or prints, so one that is refused leaves every file as it was
struct OpenedFiles {
    earlier: Vec<OpenedFile>,
    last: OpenedFile,
    /// Set once the files are this run's, emptied and ready for its prints
    taken: OnceLock<()>,
}

struct OpenedFile {
    path: PathBuf,
    file: UserFile,
    /// Whether opening it made the file
    made: bool,
}

impl OpenedFile {
    fn open(path: &Path) -> io::Result<Self> {
        let made = File::create_new(path);
        let (file, made) = match made {
            Ok(file) => (file, true),
            // a failure here is the open's own, which also reports why no file could be made
            Err(_) => {
                let mut options = File::options();
                (
                    options
                        .write(true)
                        .create(true)
                        .truncate(false)
                        .open(path)?,
                    false,
                )
            }
        };
        Ok(Self {
            path: path.into(),
            file: UserFile::new(file)?,
            made,
        })
    }
}

impl OpenedFiles {
    fn open(files: &UserFiles) -> io::Result<Self> {
        let earlier = files.earlier.iter().map(|path| OpenedFile::open(path));
        Ok(Self {
            earlier: earlier.collect::<io::Result<_>>()?,
            last: OpenedFile::open(&files.last)?,
            taken: OnceLock::new(),
        })
    }

    /// Makes the files this run's, emptied as TLC leaves them before it prints
    fn take(&self) -> io::Result<&UserFile> {
        if self.taken.get().is_none() {
            for opened in self.earlier.iter().chain([&self.last]) {
                opened.file.empty()?;
            }
            self.taken.get_or_init(|| ());
        }
        Ok(&self.last.file)
    }
}

impl Drop for OpenedFiles {
    fn drop(&mut self) {
        if self.taken.get().is_some() {
            return;
        }
        for opened in self.earlier.iter().chain([&self.last]) {
            if opened.made {
                // one that stays is empty, which no reader takes for prints
                let _ = std::fs::remove_file(&opened.path);
            }
        }
    }
}

/// Where the spec's prints go
enum UserLog {
    /// No `-userFile`: standard output
    Console,
    /// `-userFile`s not opened yet, as a command that stops before it runs leaves them
    /// untouched
    Named(UserFiles),
    Open(OpenedFiles),
}

/// Where a command's prints go once its `-userFile`s are open
pub(crate) enum UserOutput {
    Console,
    File,
}

/// An open `-userFile`, by whether what it took can be taken back
enum UserFile {
    /// A regular file, which a failed write or commit leaves as it was before
    Regular(File),
    /// A pipe or a device, which keeps every byte it took
    Stream(File),
}

impl UserFile {
    /// Empties a regular file
    fn empty(&self) -> io::Result<()> {
        match self {
            Self::Regular(file) => file.set_len(0),
            Self::Stream(_) => Ok(()),
        }
    }

    fn new(file: File) -> io::Result<Self> {
        Ok(if file.metadata()?.is_file() {
            Self::Regular(file)
        } else {
            Self::Stream(file)
        })
    }

    /// Writes `prints` and runs `commit`, so that a failure of either leaves none of `prints`
    /// in a regular file and `commit` does not run once writing them failed. A stream takes
    /// them after `commit`, which a write that then fails cannot undo
    fn write<'a>(
        &self,
        prints: impl IntoIterator<Item = &'a Vec<String>>,
        commit: impl FnOnce() -> io::Result<()>,
    ) -> io::Result<()> {
        match self {
            Self::Regular(file) => {
                let mut file: &File = file;
                let start = file.stream_position()?;
                let Err(error) = write_prints(file, prints).and_then(|()| commit()) else {
                    return Ok(());
                };
                match file
                    .set_len(start)
                    .and_then(|()| file.seek(SeekFrom::Start(start)))
                {
                    Ok(_) => Err(error),
                    Err(e) => Err(io::Error::new(
                        error.kind(),
                        format!("{error}; cannot restore the user output log file: {e}"),
                    )),
                }
            }
            Self::Stream(file) => {
                commit()?;
                write_prints(file, prints)
            }
        }
    }
}

fn write_prints<'a>(
    mut file: &File,
    prints: impl IntoIterator<Item = &'a Vec<String>>,
) -> io::Result<()> {
    for p in prints {
        writeln!(file, "{}", print_text(p))?;
    }
    file.flush()
}

pub(crate) struct Printer {
    pub(crate) simulation_seed: Option<i64>,
    stream: Stream,
    user: UserLog,
    workers: u32,
    dfid: Option<u32>,
    defer_init: bool,
    warn: bool,
    warnings: Vec<(String, &'static str)>,
    started: Instant,
    /// Whether a warning of TLC's own has been printed, after the first of which TLC's plain
    /// output no longer says how to turn warnings off
    warned: AtomicBool,
    /// What live progress printed of the messages before the answer, which come once
    live: Mutex<Live>,
}

/// The messages before a check's answer that its live progress already printed
#[derive(Clone, Copy, Default)]
struct Live {
    /// Every message up to the initial states, and how many prints among them
    head: Option<usize>,
    /// The count of initial states
    init: bool,
}

pub(crate) struct Transcript<'a> {
    printer: &'a Printer,
    resolved: &'a Resolved<'a>,
    prepared: PreparedTranscript<'a>,
}

impl Transcript<'_> {
    /// Commits the check's other writes with the prints the `-userFile` has yet to take,
    /// which a regular file keeps only when `commit` succeeds
    pub(crate) fn commit_user(&self, commit: impl FnOnce() -> io::Result<()>) -> io::Result<()> {
        let UserLog::Open(files) = &self.printer.user else {
            return commit();
        };
        let prepared = &self.prepared;
        let live = self.printer.printed().head;
        let prints = prepared
            .startup
            .constants
            .iter()
            .chain(prepared.startup.assumptions)
            .chain(prepared.events.iter().filter_map(|e| match e {
                Event::Print(p) => Some(*p),
                _ => None,
            }))
            .skip(live.unwrap_or(0));
        files.take()?.write(prints, commit)
    }

    pub(crate) fn emit(self) -> ExitCode {
        self.printer.answer(self.resolved, self.prepared)
    }
}

impl Printer {
    pub(super) fn new(
        tool: bool,
        user: Option<UserFiles>,
        request: &crate::request::Request,
        warnings: Vec<(String, &'static str)>,
    ) -> Self {
        let opts = &request.options;
        let stream = Stream(tool);
        let warn = opts.after_assigned != AfterAssigned::Walk;
        Self {
            stream,
            simulation_seed: None,
            user: user.map_or(UserLog::Console, UserLog::Named),
            workers: opts.workers,
            dfid: match request.mode {
                crate::request::Mode::Dfid(n) => Some(n.get()),
                _ => None,
            },
            defer_init: opts.continue_search,
            warn,
            warnings,
            started: Instant::now(),
            warned: AtomicBool::new(false),
            live: Mutex::default(),
        }
    }

    /// Whether its messages are framed, as under `-tool`
    pub(crate) fn framed(&self) -> bool {
        self.stream.0
    }

    fn printed(&self) -> Live {
        *self.live.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// Shows a search's progress among TLC's messages, after those before the search, which
    /// give what startup printed (`prints`) and found
    pub(crate) fn live(
        self: Arc<Self>,
        prints: Vec<Vec<String>>,
        messages: CheckMessages,
    ) -> (Box<dyn Render>, Cadence) {
        let cadence = Cadence::from_env(Cadence {
            first: Duration::from_secs(3),
            every: Duration::from_secs(60),
        });
        let live = LiveTranscript {
            printer: self,
            prints,
            messages,
        };
        (Box::new(live), cadence)
    }
    /// Opens the `-userFile`s, once the command has passed the checks that can stop it before
    /// it runs, so one that names a file TLC could not create stops here
    pub(crate) fn open_user_files(&mut self) -> Result<UserOutput, ExitCode> {
        let UserLog::Named(files) = &self.user else {
            return Ok(UserOutput::Console);
        };
        match OpenedFiles::open(files) {
            Ok(files) => {
                self.user = UserLog::Open(files);
                Ok(UserOutput::File)
            }
            Err(_) => Err(bad_command(
                self.stream.0,
                &super::ArgError::Tlc("Failed to create user output log file.".into()),
            )),
        }
    }
    fn preamble(&self) {
        self.stream.version();
        if self.warn {
            for (flag, why) in &self.warnings {
                self.stream
                    .emit(1000, 3, format_args!("{flag} is ignored: {why}"));
            }
        }
    }
    fn opening(&self, engine: Option<&str>) {
        let s = self.stream;
        let engine = engine.map_or(String::new(), |e| format!(" ({e})"));
        if self.dfid.is_some() {
            s.emit(
                2271,
                0,
                format_args!(
                    "Running depth-first search Model-Checking with 1 worker on the CPU{engine}."
                ),
            );
            return;
        }
        let n = self.workers;
        let plural = if n == 1 { "" } else { "s" };
        if let Some(seed) = self.simulation_seed {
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
    /// Writes what the spec printed to the `-userFile`, which stays as it was where that is
    /// nothing
    fn write_user(&self, prints: &[Vec<String>]) -> io::Result<()> {
        match &self.user {
            UserLog::Open(files) if !prints.is_empty() => files.take()?.write(prints, || Ok(())),
            UserLog::Open(_) | UserLog::Console | UserLog::Named(_) => Ok(()),
        }
    }

    /// Empties the `-userFile`s for a stop that is TLC's own
    fn take_user_files(&self) -> io::Result<()> {
        match &self.user {
            UserLog::Open(files) => files.take().map(drop),
            UserLog::Console | UserLog::Named(_) => Ok(()),
        }
    }

    fn prints(&self, prints: &[Vec<String>]) {
        if matches!(self.user, UserLog::Console) {
            for p in prints {
                println!("{}", print_text(p));
            }
        }
    }

    /// TLC's stop on the configuration, `id`, after what startup printed computing the
    /// constants and the warnings TLC printed then for the constant invariants it met first,
    /// `warned`
    pub(crate) fn configuration(
        &self,
        id: u16,
        message: &str,
        prints: &[Vec<String>],
        warned: &[String],
    ) -> ExitCode {
        if self.printed().head.is_none() {
            self.preamble();
            if let Err(e) = self
                .take_user_files()
                .and_then(|()| self.write_user(prints))
            {
                return self.write_fault(e);
            }
            self.start(&[], None);
            self.prints(prints);
            if self.warn {
                for inv in warned {
                    self.constant_invariant(inv);
                }
            }
        }
        self.stream.emit(id, 1, message);
        self.finish(StopKind::Config.exit_code())
    }

    pub(crate) fn number_too_big(
        &self,
        site: warpspec_interp::NumeralSite,
        message: &str,
    ) -> ExitCode {
        self.preamble();
        if let Err(e) = self.take_user_files() {
            return self.write_fault(e);
        }
        let id = match site {
            warpspec_interp::NumeralSite::Cfg => {
                self.opening(None);
                1000
            }
            warpspec_interp::NumeralSite::Spec => {
                self.start(&[], None);
                2265
            }
        };
        self.stream.emit(id, 1, message);
        self.finish(255)
    }

    pub(crate) fn config_error(&self, kind: ErrorKind, message: &str) -> ExitCode {
        self.preamble();
        if let Err(e) = self.take_user_files() {
            return self.write_fault(e);
        }
        self.opening(None);
        self.stream.emit(kind.tlc_code(), 1, message);
        let code = StopKind::Config.exit_code();
        if kind == ErrorKind::Unreadable {
            ExitCode::from(code)
        } else {
            self.finish(code)
        }
    }

    pub(crate) fn stop(&self, tag: StopTag, message: &str, prints: &[Vec<String>]) -> ExitCode {
        let kind = tag.kind();
        if kind == StopKind::Config {
            return self.configuration(5002, message, prints, &[]);
        }
        let live = self.printed().head;
        if live.is_none() {
            self.preamble();
        }
        // a stop reports only what startup printed, which a live head already did
        let prints = prints.get(live.unwrap_or(0)..).unwrap_or_default();
        let taken = match kind {
            StopKind::Spec => self.take_user_files(),
            _ => Ok(()),
        };
        if let Err(e) = taken.and_then(|()| self.write_user(prints)) {
            return self.write_fault(e);
        }
        if self.simulation_seed.is_some() && kind != StopKind::Spec {
            self.start(&[], None);
        }
        self.prints(prints);
        match kind {
            StopKind::Spec if live.is_none() => {
                self.start(&[], None);
                self.stream.emit(
                    3002,
                    1,
                    format_args!("Parsing or semantic analysis failed.\n{message}"),
                );
            }

            _ => self.stream.emit(1000, 1, message),
        }
        self.finish_stop(tag, message)
    }

    fn write_fault(&self, e: std::io::Error) -> ExitCode {
        self.stream.emit(1000, 1, &e);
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

    pub(crate) fn prepare<'a>(
        &'a self,
        resolved: &'a Resolved<'_>,
    ) -> Result<Transcript<'a>, String> {
        let prepared = PreparedTranscript::try_from(resolved).map_err(|e| e.to_string())?;
        Ok(Transcript {
            printer: self,
            resolved,
            prepared,
        })
    }

    fn answer(&self, resolved: &Resolved<'_>, prepared: PreparedTranscript<'_>) -> ExitCode {
        let a = resolved.answer;
        let s = self.stream;
        let messages = match a {
            Answer::Settled(r) => &r.messages,
            Answer::Finished(r) => &r.report.messages,
        };
        let live = self.printed().head;
        if live.is_none() {
            self.preamble();
            self.start(&resolved.warnings, None);
            self.startup(&prepared.startup, messages);
        }
        let dfid = self.dfid.map(|bound| DfidEvents {
            bounded: resolved
                .stats
                .as_ref()
                .is_some_and(|t| t.depth.saturating_add(1) >= u64::from(bound)),
            bare_states: matches!(a.verdict(), Verdict::Deadlock | Verdict::NextError { .. }),
        });
        s.events(prepared.events, Some(self), dfid);
        self.finish(resolved.code)
    }

    /// TLC computes the constants, warns of the cfg's checks, then checks the ASSUMEs
    fn startup(&self, prints: &StartupPrints<'_>, messages: &CheckMessages) {
        self.prints(prints.constants);
        self.warnings(messages);
        self.prints(prints.assumptions);
    }

    /// A warning TLC prints through `MP.printWarning`, the first of which in a run TLC's plain
    /// output follows with how to turn warnings off
    fn warning(&self, id: u16, text: impl Display) {
        if self.stream.0 || self.warned.swap(true, Ordering::Relaxed) {
            self.stream.emit(id, 3, text);
        } else {
            self.stream.emit(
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
        let s = self.stream;
        if self.warn {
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

/// `warpspec tlc`'s progress on standard output, in TLC's order: the messages before the
/// search with the first report, the count of initial states once it is known, then a progress
/// message a report
struct LiveTranscript {
    printer: Arc<Printer>,
    prints: Vec<Vec<String>>,
    messages: CheckMessages,
}

impl LiveTranscript {
    /// The messages before the search, which the answer then leaves out; false where the
    /// `-userFile` took none of them, which the answer reports
    fn head(&self, engine: &str) -> bool {
        let p = &self.printer;
        if p.write_user(&self.prints).is_err() {
            return false;
        }
        p.preamble();
        let stale: Vec<_> = crate::pcal::check_stale_files(&self.messages.modules)
            .into_iter()
            .map(|(_, _, message)| message)
            .collect();
        p.start(&stale, Some(engine));
        p.startup(
            &StartupPrints::split(&self.prints, &self.messages),
            &self.messages,
        );
        if p.dfid.is_none() {
            p.stream.emit(2189, 0, INIT_START);
        }
        true
    }
}

impl Render for LiveTranscript {
    fn render(&mut self, search: &Search, counts: &Snapshot, tick: &Tick) {
        let p = &self.printer;
        let s = p.stream;
        let mut live = p.live.lock().unwrap_or_else(PoisonError::into_inner);
        if live.head.is_none() {
            if !self.head(search.engine) {
                return;
            }
            live.head = Some(self.prints.len());
        }
        if let Some(notice) = &tick.notice {
            s.emit(1000, 0, notice);
        }
        let init = match *counts {
            Snapshot::Bfs {
                init,
                init_generated,
                ..
            } => init.zip(init_generated),
            Snapshot::Dfid { init, .. } => Some((init, init)),
            Snapshot::Simulate { .. } => None,
        };
        // continued initial violations come from the finished transcript, before these totals
        if !p.defer_init
            && let (false, Some((distinct, generated))) = (live.init, init)
        {
            let count = InitCount {
                generated,
                distinct,
            };
            if p.dfid.is_some() {
                s.dfid_init(count);
            } else {
                s.init(count);
            }
            live.init = true;
        }
        match *counts {
            Snapshot::Bfs {
                depth,
                generated,
                distinct,
                queue,
                ..
            } if p.dfid.is_none() => {
                let minute = |rate: f64| grouped((rate * 60.) as u64);
                let (spm, dspm) = tick.rates(counts);
                s.emit(
                    2200,
                    0,
                    format_args!(
                        "Progress({depth}) at {}: {} states generated ({} s/min), {} distinct states found ({} ds/min), {} states left on queue.",
                        now(),
                        grouped(generated),
                        minute(spm),
                        grouped(distinct),
                        minute(dspm),
                        grouped(queue)
                    ),
                );
            }
            Snapshot::Bfs {
                generated,
                distinct,
                ..
            }
            | Snapshot::Dfid {
                generated,
                distinct,
                ..
            } => s.dfid_progress(generated, distinct),
            Snapshot::Simulate { .. } => {}
        }
        let _ = std::io::stdout().flush();
    }

    fn note(&mut self, text: &str) {
        self.printer.stream.emit(1000, 0, text);
    }

    fn finish(&mut self, restart: Option<String>) {
        if let Some(notice) = restart {
            self.note(&notice);
        }
    }
}

const INIT_START: &str = "Computing initial states...";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TranscriptError {
    InvalidPrintRange,
    InvalidRow,
    MissingRow,
    InvalidHeader,
    MissingCheck,
    RefusedCheck,
    MissingLoopTarget,
}

impl Display for TranscriptError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Cannot render the TLC transcript: {self:?}")
    }
}

#[derive(Clone, Copy)]
struct DfidEvents {
    bounded: bool,
    bare_states: bool,
}

enum Event<'a> {
    Frame(u16, u8, String),
    Nested {
        id: u16,
        prefix: String,
        code: u16,
        reason: String,
        suffix: String,
    },
    Print(&'a Vec<String>),
    Row(State<'a>),
    CloseLoop {
        target: u64,
        action: &'a str,
    },
    Stutter(u64, bool),
    Init(InitCount),
    Live(&'a Stats),
    LiveDone,
    Coverage(&'a CoverageReport),
    Summary(&'a Stats),
}

/// What startup printed, either side of TLC's warnings on the cfg's checks
#[derive(Default)]
struct StartupPrints<'a> {
    /// Computing the constants and reading the cfg
    constants: &'a [Vec<String>],
    /// Checking the ASSUMEs
    assumptions: &'a [Vec<String>],
}

impl<'a> StartupPrints<'a> {
    fn split(prints: &'a [Vec<String>], messages: &CheckMessages) -> Self {
        let at = messages
            .before_assumptions
            .map_or(prints.len(), |n| n.min(prints.len()));
        let (constants, assumptions) = prints.split_at(at);
        Self {
            constants,
            assumptions,
        }
    }
}

#[derive(Default)]
struct PreparedTranscript<'a> {
    simulation: Option<&'a warpspec_interp::Simulation>,
    native_trace: bool,
    post_start: Option<usize>,
    startup: StartupPrints<'a>,
    events: Vec<Event<'a>>,
}

struct Recorded<'a> {
    verdict: &'a Verdict,
    message: &'a str,
    trace: Option<&'a Trace>,
    init: Option<&'a InitDiagnostic>,
    warn_stuttering: bool,
    checks: &'a [PostconditionOutcome],
    events: &'a [OutputEvent<Vec<String>>],
}

impl<'a> TryFrom<&'a Resolved<'_>> for PreparedTranscript<'a> {
    type Error = TranscriptError;

    fn try_from(resolved: &'a Resolved<'_>) -> Result<Self, Self::Error> {
        let a = resolved.answer;
        let verdict = a.verdict();
        let states = States::shown(resolved).ok_or(TranscriptError::InvalidRow)?;
        let mut out = Self::default();
        let report = match a {
            Answer::Settled(r) => {
                out.startup = StartupPrints::split(&r.prints, &r.messages);
                if let Some(stats) = &resolved.stats {
                    out.emit(2189, 0, "Computing initial states...");
                    out.events.push(Event::Init(InitCount::default()));
                    out.completed();
                    out.events.push(Event::Summary(stats));
                } else {
                    out.header(verdict, &resolved.message, states.0.first(), None, None)?;
                }
                return Ok(out);
            }
            Answer::Finished(r) => &r.report,
        };
        let groups = report
            .print_groups()
            .ok_or(TranscriptError::InvalidPrintRange)?;
        let messages = &report.messages;
        out.startup = StartupPrints::split(groups.startup, messages);
        out.simulation = a.simulation();
        if out.simulation.is_none() {
            out.emit(2189, 0, INIT_START);
        }
        if let Verdict::Continued(items) = verdict {
            let split = items.partition_point(|f| f.initial());
            let mut cursor = groups.startup.len();
            for (failures, end, count) in [
                (
                    &items[..split],
                    cursor + groups.initial.len(),
                    report.stats.init,
                ),
                (&items[split..], report.prints.len(), None),
            ] {
                for f in failures {
                    let at = f.display.as_ref().map_or(end, |d| d.before);
                    out.prints(
                        report
                            .prints
                            .get(cursor..at)
                            .ok_or(TranscriptError::InvalidPrintRange)?,
                    );
                    cursor = at;
                    out.continued(
                        a,
                        f,
                        report.init_diagnostic.as_ref(),
                        messages.evaluation.as_deref(),
                    )?;
                }
                out.prints(
                    report
                        .prints
                        .get(cursor..end)
                        .ok_or(TranscriptError::InvalidPrintRange)?,
                );
                cursor = end;
                if let Some(count) = count {
                    out.events.push(Event::Init(count));
                }
            }
        } else {
            out.prints(groups.initial);
            if let Some(sim) = out.simulation
                && !matches!(verdict, Verdict::InitError { .. })
            {
                let generated = sim
                    .stats
                    .initial
                    .map_or(sim.stats.states_generated, |i| i.0);
                out.emit(
                    2269,
                    0,
                    format_args!("Computed {generated} initial states..."),
                );
            }
            if let Some(init) = report.stats.init {
                out.events.push(Event::Init(init));
            }
            out.prints(groups.search);
            if out.simulation.is_none()
                && messages.temporal.is_some()
                && matches!(verdict, Verdict::Passed | Verdict::LivenessViolated { .. })
            {
                out.events.push(Event::Live(&report.stats));
                if matches!(verdict, Verdict::Passed) {
                    out.events.push(Event::LiveDone);
                }
            }
            out.recorded(
                Recorded {
                    verdict,
                    message: &resolved.message,
                    trace: report.trace.as_ref(),
                    init: report.init_diagnostic.as_ref(),
                    warn_stuttering: messages.warn_stuttering && out.simulation.is_none(),
                    checks: a.checks(),
                    events: a.events(),
                },
                states,
            )?;
        }
        out.prints(&report.liveness_prints);
        if let Some(why) = resolved.resolution_error() {
            out.emit(1000, 1, why);
        }
        if let Some(sim) = out.simulation {
            if sim.stats.initial.is_none() && matches!(verdict, Verdict::Violated { .. }) {
                return Ok(out);
            }
            // TLC closes a failed behavior before it calls the postconditions
            let post = out
                .post_start
                .filter(|_| sim.stats.failing_trace.is_some())
                .map(|at| out.events.split_off(at));
            let generated = sim.stats.states_generated;
            let count = sim.stats.traces_completed
                + u64::from(sim.stats.initial.is_some() && sim.stats.failing_trace.is_some());
            let progress = format!(
                "Progress({count}) at {}: {generated} states generated, -1 distinct states found, -1 states left on queue.",
                now()
            );
            out.emit(2209, 0, &progress);
            if resolved.code == 0 {
                out.emit(2209, 0, &progress);
            }
            if resolved.code != 10 {
                let seed = sim.seed as i64;
                let aril = sim.aril;
                out.emit(2210, 0, format_args!("The number of states generated: {generated}\nSimulation using seed {seed} and aril {aril}"));
            }
            if matches!(verdict, Verdict::LivenessViolated { .. }) {
                out.emit(2209, 0, &progress);
            }
            if let Some(events) = post {
                out.events.extend(events);
            }
            return Ok(out);
        }
        if matches!(verdict, Verdict::LivenessViolated { .. }) {
            out.events.push(Event::LiveDone);
        }
        if resolved.code == 0 {
            out.completed();
        }
        out.stack(
            verdict,
            report.init_diagnostic.as_ref(),
            messages.evaluation.as_deref(),
        );
        if let Some(stats) = &resolved.stats {
            // TLC prints no coverage of a search that ended with no totals
            if let Some(coverage) = a.coverage() {
                out.events.push(Event::Coverage(coverage));
            }
            out.events.push(Event::Summary(stats));
            if (resolved.code == 0
                || matches!(verdict, Verdict::Continued(items) if items.iter().any(|f| matches!(f.kind, K::InvariantError { at: ContinueRaise::Kept { replay: Replay::Quiet, .. }, .. })))
                || matches!(
                    verdict,
                    Verdict::LivenessError { .. }
                        | Verdict::InvariantError {
                            at: InvariantErrorAt::Successor(Replay::Quiet),
                            ..
                        }
                ))
                && let Some((avg, min, max, p95)) = messages
                    .outdegree
                    .as_ref()
                    .and_then(|samples| samples.summary())
            {
                out.emit(2268, 0, format_args!("The average outdegree of the complete state graph is {avg} (minimum is {min}, the maximum {max} and the 95th percentile is {p95})."));
            }
        }
        Ok(out)
    }
}

impl<'a> PreparedTranscript<'a> {
    fn completed(&mut self) {
        self.emit(
            2193,
            0,
            "Model checking completed. No error has been found.",
        );
    }

    fn emit(&mut self, id: u16, class: u8, text: impl Display) {
        self.events.push(Event::Frame(id, class, text.to_string()));
    }

    fn prints(&mut self, lines: &'a [Vec<String>]) {
        self.events.extend(lines.iter().map(Event::Print));
    }

    fn recorded(&mut self, input: Recorded<'a>, states: States<'a>) -> Result<(), TranscriptError> {
        let Recorded {
            verdict,
            message,
            trace,
            init,
            warn_stuttering,
            checks,
            events,
        } = input;
        let initial = self.simulation.is_some_and(|w| w.stats.initial.is_none());
        let last_only = self.simulation.is_some_and(|w| w.depth == i32::MAX as u64)
            && !matches!(verdict, Verdict::LivenessViolated { .. });
        let mut rows = states.0.into_iter().peekable();
        let mut pending = None;
        let mut header = false;
        for event in events {
            match event {
                OutputEvent::Header => {
                    if header {
                        return Err(TranscriptError::InvalidHeader);
                    }
                    header = true;
                    if !matches!(verdict, Verdict::Continued(_)) {
                        self.header(verdict, message, rows.peek(), trace, init)?;
                    }
                }
                OutputEvent::Behavior if last_only => self.emit(2120, 0, "The error state is:\n"),
                OutputEvent::Behavior => match verdict {
                    Verdict::PropertyViolated {
                        kind: PropertyKind::SafetyTemporal,
                        ..
                    } => self.counterexample(),
                    _ => self.emit(2121, 1, "The behavior up to this point is:"),
                },
                OutputEvent::Print(values) => self.events.push(Event::Print(values)),
                OutputEvent::Row => {
                    let row = rows.next().ok_or(TranscriptError::MissingRow)?;
                    if initial
                        && !(self.native_trace && matches!(verdict, Verdict::InvariantError { .. }))
                    {
                        continue;
                    }
                    if last_only {
                        if rows.peek().is_none() {
                            self.emit(2216, 4, format_args!(":\n{}", row.variables));
                        }
                        continue;
                    }
                    if !matches!(
                        trace.and_then(Trace::failure),
                        Some(
                            TraceFailure::Invariant(InvariantSite::InitialState)
                                | TraceFailure::InitialProperty
                        )
                    ) {
                        self.events.push(Event::Row(row));
                    }
                    if rows.peek().is_none()
                        && let Verdict::LivenessViolated { lasso, .. } = verdict
                    {
                        self.close_loop(lasso, warn_stuttering)?;
                    }
                }
                OutputEvent::Interrupted => {
                    if let Some(error) = trace
                        .and_then(|t| t.recovery.as_ref())
                        .and_then(|r| r.rebuild_error.as_ref())
                    {
                        self.unexpected(fault_code(error), error);
                    } else {
                        self.emit(1000, 1, "TLC could not recover the next state.");
                    }
                    // TLC prints no state past the one it could not rebuild, though the trace the
                    // search found may hold more
                    rows.by_ref().for_each(drop);
                }
                OutputEvent::Checking => {
                    self.post_start = Some(self.events.len());
                    if pending.replace(checks.iter()).is_some() {
                        return Err(TranscriptError::MissingCheck);
                    }
                }
                OutputEvent::Checked => self.checked(
                    pending
                        .as_mut()
                        .and_then(Iterator::next)
                        .ok_or(TranscriptError::MissingCheck)?,
                )?,
            }
        }
        if self.simulation.is_none()
            && checks
                .iter()
                .any(|p| matches!(p.held, PostconditionHeld::Refused(_)))
        {
            return Err(TranscriptError::RefusedCheck);
        }
        if pending.map_or(checks.len(), |left| left.len()) != 0 {
            return Err(TranscriptError::MissingCheck);
        }
        if !header && !matches!(verdict, Verdict::Passed) {
            return Err(TranscriptError::InvalidHeader);
        }
        if rows.peek().is_some()
            && !matches!(
                verdict,
                Verdict::InitError {
                    at: InitStep::Incomplete,
                    ..
                } | Verdict::InvariantError {
                    at: InvariantErrorAt::Initial(_),
                    ..
                }
            )
        {
            return Err(TranscriptError::MissingRow);
        }
        Ok(())
    }

    fn close_loop(&mut self, lasso: &'a Lasso, warn: bool) -> Result<(), TranscriptError> {
        let invalid = TranscriptError::MissingLoopTarget;
        let target = lasso.stem.checked_add(1).ok_or(invalid)?;
        let back = &lasso.json["back_to"];
        if lasso.cycle == 0 || back["state"].as_u64() != Some(target) {
            return Err(invalid);
        }
        let action = lasso.back_action().ok_or(invalid)?;
        self.events.push(if lasso.cycle == 1 {
            Event::Stutter(target.checked_add(1).ok_or(invalid)?, warn)
        } else {
            Event::CloseLoop { target, action }
        });
        Ok(())
    }

    fn header(
        &mut self,
        verdict: &Verdict,
        message: &str,
        row: Option<&State<'_>>,
        trace: Option<&Trace>,
        init: Option<&InitDiagnostic>,
    ) -> Result<(), TranscriptError> {
        match verdict {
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
                if self
                    .simulation
                    .is_some_and(|sim| sim.stats.initial.is_none())
                    || trace.and_then(Trace::failure)
                        == Some(TraceFailure::Invariant(InvariantSite::InitialState)) =>
            {
                self.initial(2107, "Invariant", invariant, row)?
            }
            Verdict::Violated { .. } => self.emit(2110, 1, message),
            Verdict::Deadlock => self.emit(2114, 1, message),
            Verdict::PropertyViolated { kind, property } => match kind {
                PropertyKind::Initial => self.initial(2108, "Property", property, row)?,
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
            // `ModelChecker` reports an exception computing a successor as unexpected, inside
            // a `RuntimeException` frame, unless it is a standard module's `EvalException`
            Verdict::NextError { message, .. } if self.simulation.is_some() => {
                self.unexpected(check_code(message), message)
            }
            Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                message,
                ..
            } if self.simulation.is_some() && !self.native_trace => {
                let state = &row.ok_or(TranscriptError::MissingRow)?.variables;
                self.emit(
                    2102,
                    1,
                    format_args!("{message}\nWhile working on the initial state:\n{state}"),
                );
            }
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Initial(_),
                message,
            } if self.simulation.is_some() => self.nested(
                1000,
                &format!("Evaluating invariant {invariant} failed.\n"),
                check_code(message),
                message,
            ),
            Verdict::NextError { message, .. } => self.next_error(message),
            Verdict::InitError {
                at: InitStep::Incomplete,
                ..
            } => {
                let state = &row.ok_or(TranscriptError::MissingRow)?.variables;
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
                self.init_error(message, init, "");
            }
            Verdict::InitTemporalError {
                error, reported, ..
            } => {
                match error {
                    TlcError::Undefined(_) => self.emit(fault_code(error), 1, error),
                    _ => self.nested(1000, "", fault_code(error), error),
                }
                match reported {
                    Some(InitReported::Invariant(name)) => {
                        self.initial(2107, "Invariant", name, row)?;
                    }
                    Some(InitReported::Property(name)) => {
                        self.initial(2108, "Property", name, row)?;
                    }
                    None => {}
                }
            }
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
            Verdict::Passed | Verdict::Continued(_) => return Err(TranscriptError::InvalidHeader),
        }
        Ok(())
    }

    fn next_error(&mut self, message: &CheckError) {
        match message {
            CheckError::NonBoolean(_) | CheckError::NoChoice(_) => self.unexpected_exception(
                "java.lang.RuntimeException",
                check_code(message),
                message,
            ),
            CheckError::Raised(error) => match error.class().tlc_exception() {
                Some(TlcException::Runtime | TlcException::Fingerprint) => self
                    .unexpected_exception(
                        "java.lang.RuntimeException",
                        check_code(message),
                        message,
                    ),
                Some(TlcException::Eval) | None => self.emit(check_code(message), 1, message),
            },
            CheckError::Incomplete(_) | CheckError::Unprintable(_) => {
                self.emit(check_code(message), 1, message)
            }
        }
    }

    fn init_error(&mut self, message: &CheckError, init: Option<&InitDiagnostic>, prefix: &str) {
        if let Some(InitDiagnostic::Evaluation {
            context,
            diagnostic,
            ..
        }) = init
            && let InitialContext::AtState(state) = context.as_ref()
        {
            self.events.push(Event::Nested {
                id: 2102,
                prefix: prefix.to_owned(),
                code: check_code(&diagnostic.fault),
                reason: diagnostic.fault.to_string(),
                suffix: format!("\nWhile working on the initial state:\n{}\n", state.text),
            });
        } else {
            self.nested(1000, prefix, check_code(message), message)
        }
    }

    fn continued(
        &mut self,
        answer: &'a Answer,
        f: &'a warpspec_interp::ContinueFailure,
        init: Option<&'a InitDiagnostic>,
        replay: Option<&EvaluationDiagnostic>,
    ) -> Result<(), TranscriptError> {
        let rows = States::with_trace(answer, f.trace.as_ref())
            .ok_or(TranscriptError::InvalidRow)?
            .0;
        match &f.kind {
            K::Invariant(name) if f.depth == 1 => {
                return self.initial(2107, "Invariant", name, rows.first());
            }
            K::Invariant(name) => self.emit(2110, 1, format_args!("Invariant {name} is violated.")),
            K::Deadlock => self.emit(2114, 1, "Deadlock reached."),
            K::InvariantError {
                name,
                message,
                at: ContinueRaise::Initial(_),
            } => self.init_error(
                message,
                init,
                &format!("Evaluating invariant {name} failed on an initial state:\n"),
            ),
            K::InitError { message, .. } => {
                self.init_error(message, init, "Evaluating Init failed: ")
            }
            K::InvariantError {
                name,
                message,
                at: ContinueRaise::Kept { .. } | ContinueRaise::Pruned(_),
            } => {
                self.nested(
                    2111,
                    &format!("Evaluating invariant {name} failed.\n"),
                    check_code(message),
                    message,
                );
            }
            K::NextError { message, .. } => self.next_error(message),
            K::InitIncomplete { message } => {
                let state = &rows.first().ok_or(TranscriptError::MissingRow)?.variables;
                self.emit(
                    2102,
                    1,
                    format_args!("{message}\nWhile working on the initial state:\n{state}\n"),
                );
            }
        }
        if !f.initial() {
            if let Some(display) = &f.display {
                self.recorded(
                    Recorded {
                        verdict: answer.verdict(),
                        message: "",
                        trace: f.trace.as_ref(),
                        init,
                        warn_stuttering: false,
                        checks: &[],
                        events: display.first.events(),
                    },
                    States(rows),
                )?;
            } else if !rows.is_empty() {
                self.emit(2121, 1, "The behavior up to this point is:");
                self.events.extend(rows.into_iter().map(Event::Row));
            }
        }
        if let K::InvariantError {
            message,
            at: ContinueRaise::Kept { .. } | ContinueRaise::Pruned(_),
            ..
        } = &f.kind
        {
            self.next_error(message);
            self.repeated_behavior(answer, f)?;
        }
        for (name, trace) in &f.diagnostics {
            let rows = States::with_trace(answer, Some(trace))
                .ok_or(TranscriptError::InvalidRow)?
                .0;
            if f.initial() {
                self.initial(2107, "Invariant", name, rows.first())?;
            } else {
                self.emit(2110, 1, format_args!("Invariant {name} is violated."));
                self.emit(2121, 1, "The behavior up to this point is:");
                self.events.extend(rows.into_iter().map(Event::Row));
            }
        }
        if let Some(diagnostic) = replay
            && matches!(f.kind, K::NextError { .. } | K::InvariantError { .. })
        {
            if let K::InvariantError { name, .. } = &f.kind {
                self.nested(
                    2111,
                    &format!("Evaluating invariant {name} failed.\n"),
                    check_code(&diagnostic.fault),
                    &diagnostic.fault,
                );
                self.repeated_behavior(answer, f)?;
            }
            if matches!(diagnostic.stack, DiagnosticStack::Nested(_)) {
                self.next_error(&diagnostic.fault);
            }
            self.repeated_behavior(answer, f)?;
            self.diagnostic(Some(diagnostic));
        }
        Ok(())
    }

    fn repeated_behavior(
        &mut self,
        answer: &'a Answer,
        f: &'a warpspec_interp::ContinueFailure,
    ) -> Result<(), TranscriptError> {
        let rows =
            States::with_trace(answer, f.trace.as_ref()).ok_or(TranscriptError::InvalidRow)?;
        if let Some(transcript) = f.display.as_ref().and_then(|d| d.repeated.as_ref()) {
            return self.recorded(
                Recorded {
                    verdict: answer.verdict(),
                    message: "",
                    trace: f.trace.as_ref(),
                    init: None,
                    warn_stuttering: false,
                    checks: &[],
                    events: transcript.events(),
                },
                rows,
            );
        }
        self.emit(2121, 1, "The behavior up to this point is:");
        self.events.extend(rows.0.into_iter().map(Event::Row));
        Ok(())
    }

    fn temporal_property(&mut self, property: &str) {
        self.emit(
            2116,
            1,
            format_args!("Temporal property {property} was violated.\n"),
        );
    }

    fn counterexample(&mut self) {
        self.emit(
            2264,
            1,
            "The following behavior constitutes a counter-example:\n",
        );
    }

    fn stack(
        &mut self,
        verdict: &Verdict,
        init: Option<&'a InitDiagnostic>,
        replay: Option<&EvaluationDiagnostic>,
    ) {
        // an Init that raised prints again before TLC reports the stack it placed
        self.prints(init_replay(verdict, init));
        let diagnostic = match verdict {
            Verdict::NextError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            }
            | Verdict::ActionPropertyError {
                message,
                keep_call_stack: KeepCallStack::Kept,
                ..
            } if message.exception().is_some() => replay,
            Verdict::InitError {
                at: InitStep::Predicate | InitStep::State(_),
                ..
            }
            | Verdict::InvariantError {
                at: InvariantErrorAt::Initial(_),
                ..
            }
            | Verdict::InitPropertyError { .. } => match init {
                Some(InitDiagnostic::Evaluation { diagnostic, .. }) => Some(diagnostic),
                Some(InitDiagnostic::Predicate { stack, .. }) => return self.nested_stack(stack),
                _ => None,
            },
            Verdict::Continued(_) => match init {
                Some(InitDiagnostic::Evaluation { diagnostic, .. }) => Some(diagnostic),
                Some(InitDiagnostic::Predicate { stack, .. }) => return self.nested_stack(stack),
                _ => return,
            },
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Deadlock
            | Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::InvariantError { .. }
            | Verdict::InitError { .. }
            | Verdict::NextError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitTemporalError { .. } => return,
        };
        self.diagnostic(diagnostic);
    }

    fn diagnostic(&mut self, diagnostic: Option<&EvaluationDiagnostic>) {
        match diagnostic {
            Some(EvaluationDiagnostic {
                stack:
                    DiagnosticStack::Fingerprint {
                        frames,
                        source,
                        pushed,
                    },
                fault,
            }) => {
                let positions = positions(frames.iter().chain(source).chain(pushed));
                self.emit(2147, 1, format_args!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n{positions}\n\nReason:\n{fault}"));
            }
            // `FingerprintException.getTrace` with no call stack numbers its one entry itself
            Some(EvaluationDiagnostic {
                stack: DiagnosticStack::State { source },
                fault,
            }) => {
                let at = source.location();
                self.emit(2147, 1, format_args!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n0) {at}\n\nReason:\n{fault}"));
            }
            Some(EvaluationDiagnostic {
                stack: DiagnosticStack::Nested(frames),
                ..
            }) => self.nested_stack(frames),
            None => self.emit(
                2103,
                1,
                "The error occurred when TLC was evaluating the nested expressions.",
            ),
        }
    }

    fn nested_stack(&mut self, frames: &[warpspec_interp::SpecLoc]) {
        let stack = if frames.is_empty() {
            "    The error call stack is empty.".to_string()
        } else {
            positions(frames.iter())
        };
        self.emit(2103, 1, format_args!("The error occurred when TLC was evaluating the nested\nexpressions at the following positions:\n{stack}\n"));
    }

    fn checked(&mut self, p: &PostconditionOutcome) -> Result<(), TranscriptError> {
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
            PostconditionHeld::Failed { message, .. } => self.nested(
                2405,
                &format!("Evaluating postcondition {} at {} failed.\n", p.name, p.at),
                check_code(message),
                message,
            ),
            PostconditionHeld::Refused(why) if self.simulation.is_some() => self.emit(1000, 1, why),
            PostconditionHeld::Refused(_) => return Err(TranscriptError::RefusedCheck),
        }
        Ok(())
    }
}

fn positions<'a>(frames: impl Iterator<Item = &'a warpspec_interp::SpecLoc>) -> String {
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

impl PreparedTranscript<'_> {
    fn nested(&mut self, id: u16, prefix: &str, code: u16, message: impl Display) {
        self.events.push(Event::Nested {
            id,
            prefix: prefix.into(),
            code,
            reason: message.to_string(),
            suffix: String::new(),
        });
    }
    fn unexpected(&mut self, code: u16, error: impl Display) {
        self.unexpected_exception("tlc2.tool.EvalException", code, error);
    }
    fn unexpected_exception(&mut self, class: &str, code: u16, error: impl Display) {
        self.nested(1000,&format!("TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a {class}\n: "),code,error);
    }
    fn tableau(&mut self, failure: &TableauError) {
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
    fn initial(
        &mut self,
        id: u16,
        kind: &str,
        name: &str,
        row: Option<&State<'_>>,
    ) -> Result<(), TranscriptError> {
        let state = &row.ok_or(TranscriptError::MissingRow)?.variables;
        self.emit(
            id,
            1,
            format_args!("{kind} {name} is violated by the initial state:\n{state}"),
        );
        Ok(())
    }
}

/// Use the same state and print schedule in a human check without TLC's startup messages
pub(crate) fn check_trace<'a>(resolved: &'a Resolved<'_>) -> Result<impl FnOnce() + 'a, String> {
    let a = resolved.answer;
    let Answer::Finished(r) = a else {
        return Err(TranscriptError::MissingRow.to_string());
    };
    let states = States::shown(resolved).ok_or_else(|| TranscriptError::InvalidRow.to_string())?;
    let mut out = PreparedTranscript {
        simulation: a.simulation(),
        native_trace: true,
        ..Default::default()
    };
    out.prints(&r.report.prints);
    if a.simulation().is_some()
        && let Verdict::NextError {
            action: Some(action),
            cause,
            ..
        } = a.verdict()
        && let Some(p) = cause.pruner()
    {
        let constraint = match p {
            warpspec_interp::Pruner::Constraint => "CONSTRAINT",
            warpspec_interp::Pruner::ActionConstraint => "ACTION_CONSTRAINT",
        };
        out.emit(1000,1,format_args!("Evaluating the {constraint} failed on the successor of state {} that action {action} built.",states.0.len()));
    }
    out.recorded(
        Recorded {
            verdict: a.verdict(),
            message: &resolved.message,
            trace: r.report.trace.as_ref(),
            init: r.report.init_diagnostic.as_ref(),
            warn_stuttering: false,
            checks: a.checks(),
            events: a.events(),
        },
        states,
    )
    .map_err(|e| e.to_string())?;
    out.prints(&r.report.liveness_prints);
    if let Some(why) = resolved.resolution_error() {
        out.emit(1000, 1, why);
    }
    Ok(move || {
        Stream(false).events(out.events, None, None);
        if let Some(stats) = &resolved.stats {
            println!("{}", totals(stats));
        }
    })
}

impl Stream {
    fn events(self, events: Vec<Event<'_>>, printer: Option<&Printer>, dfid: Option<DfidEvents>) {
        let s = self;
        let bounded = dfid.is_some_and(|d| d.bounded);
        let bare_states = dfid.is_some_and(|d| d.bare_states);
        let live = printer.map(Printer::printed).unwrap_or_default();
        for event in events {
            match event {
                Event::Frame(2189, ..) if dfid.is_some() || live.head.is_some() => {}
                Event::Init(_) if live.init => {}
                Event::Frame(2193, ..) if bounded => {}
                Event::Frame(id, class, text) => s.emit(id, class, text),
                Event::Nested {
                    id,
                    prefix,
                    code,
                    reason,
                    suffix,
                } => {
                    if s.0 && code != 1000 {
                        s.emit(id, 1, format_args!("{prefix}@!@!@STARTMSG {code}:0 @!@!@\n{reason}\n@!@!@ENDMSG {code} @!@!@{suffix}"));
                    } else {
                        s.emit(id, 1, format_args!("{prefix}{reason}{suffix}"));
                    }
                }
                Event::Print(values) => match printer {
                    Some(p) => p.prints(std::slice::from_ref(values)),
                    None => println!("{}", print_text(values)),
                },
                Event::Init(count) if dfid.is_some() => s.dfid_init(count),
                Event::Init(count) => s.init(count),
                Event::Live(stats) => s.live(stats),
                Event::LiveDone => s.live_done(),
                Event::Row(row) if bare_states => s.emit(
                    2216,
                    4,
                    format_args!("{}:\n{}\n", row.number, row.variables),
                ),
                Event::Row(row) => s.state(&row, printer.is_some()),
                Event::Stutter(n, warn) => {
                    s.emit(2218, 4, format_args!("{n}: Stuttering"));
                    if let Some(p) = printer
                        && p.warn
                        && warn
                    {
                        p.warning(2257, "The stuttering counterexample above may be caused by the absence of a behavior specification (SPECIFICATION). Only INIT and NEXT have been provided, so TLC permits infinite stuttering. To rule out such counterexamples, use SPECIFICATION Spec, with Spec asserting a suitable fairness constraint (compare Chapter 8, page 87ff of Specifying Systems at https://lamport.azurewebsites.net/tla/book.html).");
                    }
                }
                Event::CloseLoop { target, action } if s.0 => s.emit(
                    2122,
                    4,
                    format_args!("{target}: Back to state: <{action}>\n"),
                ),
                Event::CloseLoop { target, action } => {
                    println!("Back to state {target}: <{action}>\n")
                }
                Event::Coverage(c) => s.coverage(c, printer.map(|p| p.started.elapsed())),
                Event::Summary(stats) if dfid.is_some() => {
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
                Event::Summary(stats) => {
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
                }
            }
        }
    }

    fn live(self, stats: &Stats) {
        self.progress(stats);
        self.emit(2192,0,format_args!("Checking temporal properties for the complete state space with {} total distinct states at ({})",stats.distinct,now()));
    }
    /// Init and each action with where the spec writes it and how many new states it found
    /// of those it generated. TLC's counts of each subexpression, variable and invariant have
    /// no counterpart
    fn coverage(self, coverage: &CoverageReport, elapsed: Option<Duration>) {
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
        // `CostModelCreator` words the end otherwise after more than five minutes
        if elapsed.is_some_and(|e| e > Duration::from_secs(300)) {
            self.emit(2777, 0, "End of statistics (please note that for performance reasons large models\nare best checked with coverage and cost statistics disabled).");
        } else {
            self.emit(2202, 0, "End of statistics.");
        }
    }
    fn live_done(self) {
        self.emit(
            2267,
            0,
            format_args!("Finished checking temporal properties at {}", now()),
        );
    }
    fn dfid_init(self, count: InitCount) {
        self.emit(
            2208,
            0,
            format_args!(
                "Finished computing initial states: {} states generated, with {} of them distinct.",
                count.generated, count.distinct
            ),
        );
    }
    /// The depth-first checker counts neither a depth nor a queue
    fn dfid_progress(self, generated: u64, distinct: u64) {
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
    fn state(
        self,
        State {
            number,
            action,
            source,
            variables,
        }: &State,
        location: bool,
    ) {
        if location && let Some(at) = source {
            self.emit(
                2217,
                4,
                format_args!("{number}: <{action} {at}>\n{variables}"),
            );
        } else {
            self.emit(2217, 4, format_args!("{number}: <{action}>\n{variables}"));
        }
    }
}

struct State<'a> {
    number: u64,
    action: &'a str,
    source: Option<&'a str>,
    variables: String,
}
/// The action a trace row shows: the call with its arguments where the row has one, as TLC
/// names a parameterized action
fn shown_action(row: &serde_json::Value) -> Option<&str> {
    row.get("call").unwrap_or(&row["action"]).as_str()
}

/// Each variable of a state's text by name, with its lines. A value runs on over indented
/// lines, while an ALIAS's `_format` writes each variable on lines of its own, which TLC
/// diffs one by one
fn fields(variables: &str) -> Vec<(String, String)> {
    let name = |line: &str| {
        let name = line.split_once(" = ").map_or(line, |(name, _)| name);
        name.trim().to_owned()
    };
    let mut out: Vec<(String, String)> = Vec::new();
    for line in variables.split_inclusive('\n') {
        match (line.strip_prefix("/\\ "), out.last_mut()) {
            (Some(rest), _) => out.push((name(rest), line.into())),
            (None, Some((_, text))) if line.starts_with(char::is_whitespace) => text.push_str(line),
            (None, _) => out.push((name(line), line.into())),
        }
    }
    out
}

struct States<'a>(Vec<State<'a>>);
impl<'a> States<'a> {
    /// The states of the answer's trace as the check prints them, with only what changed
    /// where `-difftrace` asks for that
    fn shown(resolved: &'a Resolved<'_>) -> Option<Self> {
        let mut states = Self::parse(resolved.answer)?;
        if let Some(diff) = resolved.diff {
            let whole_last = diff == Diff::Between;
            let last = states.0.len().saturating_sub(1);
            let lines: Vec<_> = states.0.iter().map(|s| fields(&s.variables)).collect();
            for (i, state) in states.0.iter_mut().enumerate().skip(1) {
                if i < last || !whole_last {
                    let changed = lines[i].iter().filter(|f| !lines[i - 1].contains(f));
                    state.variables = changed.map(|(_, text)| text.as_str()).collect();
                }
            }
        }
        Some(states)
    }

    // read structured rows, never state boundaries inferred from user text
    fn parse(answer: &'a Answer) -> Option<Self> {
        Self::with_trace(
            answer,
            match answer {
                Answer::Finished(r) => r.report.trace.as_ref(),
                Answer::Settled(_) => None,
            },
        )
    }
    fn with_trace(answer: &'a Answer, trace: Option<&'a Trace>) -> Option<Self> {
        let mut rows = Vec::new();
        let mut displayed = answer.alias().map(|alias| alias.rows.iter());
        let mut extend = |value: &'a serde_json::Value| {
            for row in value.as_array()? {
                let number = row["state"].as_u64()?;
                let action = shown_action(row)?;
                if number != rows.len() as u64 + 1 {
                    return None;
                }
                let variables = if let Some(displayed) = &mut displayed {
                    let row = displayed.next()?;
                    let mut text = row.shown.text.clone();
                    if !matches!(row.kind, warpspec_interp::DisplayKind::Formatted)
                        && !text.is_empty()
                    {
                        text.push('\n');
                    }
                    text
                } else {
                    let vars = row["tla"].as_object()?;
                    let prefix = if vars.len() > 1 { "/\\ " } else { "" };
                    let mut text = String::new();
                    for (k, v) in vars {
                        text.push_str(&format!("{prefix}{k} = {}\n", v.as_str()?));
                    }
                    text
                };
                let source = match answer {
                    Answer::Finished(r) => r
                        .report
                        .messages
                        .diagnostic_actions
                        .get(row["action"].as_str()?)
                        .and_then(Option::as_deref),
                    Answer::Settled(_) => None,
                };
                rows.push(State {
                    source,
                    number,
                    action,
                    variables,
                });
            }
            Some(())
        };
        if let Verdict::LivenessViolated { lasso, .. } = answer.verdict() {
            if lasso.json["stem"].as_array()?.len() as u64 != lasso.stem
                || lasso.json["cycle"].as_array()?.len() as u64 != lasso.cycle
            {
                return None;
            }
            extend(&lasso.json["stem"])?;
            extend(&lasso.json["cycle"])?;
        } else if let Some(t) = trace {
            extend(&t.json["trace"])?;
        }
        if displayed.is_some_and(|mut rows| rows.next().is_some()) {
            return None;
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

#[cfg(test)]
mod tests {
    use super::*;

    fn prepare(
        verdict: &Verdict,
        events: &[OutputEvent<Vec<String>>],
        checks: &[PostconditionOutcome],
    ) -> Result<(), TranscriptError> {
        PreparedTranscript::default().recorded(
            Recorded {
                verdict,
                message: "",
                trace: None,
                init: None,
                warn_stuttering: false,
                checks,
                events,
            },
            States(vec![]),
        )
    }

    #[test]
    fn a_failed_commit_keeps_what_the_user_file_already_held() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("prints.log");
        let user = UserFile::new(File::create(&path).unwrap()).unwrap();
        let line = |s: &str| vec![vec![s.to_owned()]];
        let text = || std::fs::read_to_string(&path).unwrap();

        user.write(&line("startup"), || Ok(())).unwrap();
        let failed = user.write(&line("search"), || {
            assert_eq!(text(), "startup\nsearch\n");
            Err(io::Error::other("no room"))
        });
        assert_eq!(failed.unwrap_err().to_string(), "no room");
        assert_eq!(text(), "startup\n");
        user.write(&line("next"), || Ok(())).unwrap();
        assert_eq!(text(), "startup\nnext\n");
    }

    #[test]
    fn missing_display_row() {
        assert_eq!(
            prepare(
                &Verdict::Deadlock,
                &[OutputEvent::Header, OutputEvent::Behavior, OutputEvent::Row],
                &[]
            ),
            Err(TranscriptError::MissingRow)
        );
    }

    #[test]
    fn excess_checked_event() {
        assert_eq!(
            prepare(
                &Verdict::Passed,
                &[OutputEvent::Checking, OutputEvent::Checked],
                &[]
            ),
            Err(TranscriptError::MissingCheck)
        );
    }

    #[test]
    fn header_on_pass() {
        assert_eq!(
            prepare(&Verdict::Passed, &[OutputEvent::Header], &[]),
            Err(TranscriptError::InvalidHeader)
        );
    }

    #[test]
    fn refused_outcome() {
        let refused = PostconditionOutcome {
            kind: CheckKind::Postcondition,
            name: "Done".into(),
            at: "Order".into(),
            held: PostconditionHeld::Refused("unsupported".into()),
        };
        assert_eq!(
            prepare(
                &Verdict::Passed,
                &[OutputEvent::Checking, OutputEvent::Checked],
                &[refused]
            ),
            Err(TranscriptError::RefusedCheck)
        );
    }

    #[test]
    fn missing_loop_target() {
        let lasso = Lasso {
            stem: 0,
            cycle: 2,
            text: String::new(),
            json: serde_json::json!({"back_to":{"state":1}}),
        };
        assert_eq!(
            PreparedTranscript::default().close_loop(&lasso, false),
            Err(TranscriptError::MissingLoopTarget)
        );
    }
}
