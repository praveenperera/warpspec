//! Live progress while a long search runs
//!
//! The searches publish what they have counted into one meter for the process: the CPU
//! runner as `warpspec-progress {...}` lines on its stderr ([`runner_line`], which
//! `warpspec_host::progress` writes when [`RUNNER_ENV`] is set), the CPU drivers running in
//! this process through `warpspec_host::progress`'s hook ([`from_drivers`]), and the in-process
//! GPU searches through a plain function hook ([`gpu_hook`]). A search that stopped pauses the
//! meter while its counterexample is built, so no report shows its counts as if it still ran. While a [`Reporter`] lives, a background
//! thread reads the meter on its own schedule and hands the latest counts to a [`Render`]:
//! [`Human`] lines on stderr for `warpspec check`, or TLC's progress messages for
//! `warpspec tlc`. The interpreter also reports within wide levels, in coordinator order

#[cfg(unix)]
pub(crate) mod interrupt;

use std::io::{IsTerminal, Write};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use serde::Deserialize;

use crate::cpu_backend::CpuBackend;
use crate::outcome::{BfsTotals, InitTotals};
use crate::report::{Draft, Mode};

/// The variable that asks the runner for progress lines
pub const RUNNER_ENV: &str = "WARPSPEC_PROGRESS";
/// What starts a progress line on the runner's stderr; the rest is a JSON object
pub const RUNNER_PREFIX: &str = "warpspec-progress ";
/// The variable that overrides how often progress is shown, in seconds
pub const INTERVAL_ENV: &str = "WARPSPEC_PROGRESS_INTERVAL";

/// What a search has counted so far
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub enum Snapshot {
    /// A breadth-first search starting level `depth`, with `queue` states to expand, and
    /// `init` distinct initial states and `init_generated` generated initial states once it
    /// has seen level 1 start
    Bfs {
        depth: u64,
        generated: u64,
        distinct: u64,
        queue: u64,
        #[serde(default)]
        init: Option<u64>,
        #[serde(default)]
        init_generated: Option<u64>,
    },
    /// A depth-first search iterating to behaviors of `depth` states, from `init` distinct
    /// initial states
    Dfid {
        depth: u64,
        generated: u64,
        distinct: u64,
        #[serde(default)]
        init: Option<u64>,
    },
    /// A simulation after `traces` behaviors
    Simulate { generated: u64, traces: u64 },
}

impl Snapshot {
    pub fn generated(&self) -> u64 {
        match *self {
            Snapshot::Bfs { generated, .. }
            | Snapshot::Dfid { generated, .. }
            | Snapshot::Simulate { generated, .. } => generated,
        }
    }
}

/// What TLC's progress messages say about the check, taken from the draft when its search
/// starts
#[derive(Clone, Debug)]
pub struct Header {
    pub backend: Option<&'static str>,
    pub cpu_backend: Option<CpuBackend>,
    /// A confirmed reason to continue on the interpreter, possibly arriving mid-search
    pub reason: Option<Arc<OnceLock<String>>>,
    pub threads: Option<usize>,
    pub device: Option<String>,
    pub mode: Mode,
    /// Startup output, withheld while a speculative search could still discard it
    pub prints: Option<Vec<String>>,
    /// Stale PlusCal translation warnings detected during module loading
    pub pcal_warnings: Vec<String>,
    /// TLC would warn that symmetry during liveness checking may miss violations
    pub symmetry_warning: bool,
}

impl Header {
    fn reason(&self) -> Option<&str> {
        self.reason.as_ref()?.get().map(String::as_str)
    }

    fn notice(&self, restarted: bool, reason: Option<&str>) -> Option<String> {
        if !restarted {
            return reason.map(|why| format!("Search continues on the interpreter because {why}."));
        }
        let target = match (self.cpu_backend, self.device.as_deref().or(self.backend)) {
            (Some(cpu), _) => format!(" on the {cpu}"),
            (None, Some(device)) => format!(" on {device}"),
            (None, None) => String::new(),
        };
        let cause = reason.map_or_else(String::new, |why| format!(" because {why}"));
        Some(format!(
            "Search restarted{target}{cause}. Counts start again at Init."
        ))
    }

    /// Whether `other` runs on the same backend, device and threads
    fn runs_where(&self, other: &Header) -> bool {
        (self.backend, self.cpu_backend, self.threads, &self.device)
            == (
                other.backend,
                other.cpu_backend,
                other.threads,
                &other.device,
            )
    }

    pub fn of(draft: &Draft) -> Self {
        Self {
            backend: draft.backend,
            cpu_backend: draft.cpu_backend,
            reason: None,
            threads: draft.threads,
            device: draft.device.clone(),
            mode: draft.mode,
            prints: Some(draft.prints.clone()),
            pcal_warnings: draft.pcal_warnings.clone(),
            symmetry_warning: draft
                .symmetry_liveness
                .as_ref()
                .is_some_and(|s| s.tlc_warns()),
        }
    }
}

/// The process's meter
#[derive(Default)]
struct Meter {
    output: Output,
    diagnostics: Option<Sender<String>>,
    /// Changes only when counts restart, never when a pause adjusts the clock
    attempt: u64,
    header: Option<Header>,
    /// When the search started, which schedules the first report
    started: Option<Instant>,
    latest: Option<Snapshot>,
    /// Distinct initial states, once a breadth-first search started level 1
    init: Option<u64>,
    /// Generated initial states, once a breadth-first search started level 1
    init_generated: Option<u64>,
    /// Since when the search has stood still while its counterexample is built, so no report
    /// shows `latest` as if it still ran
    paused: Option<Instant>,
}

static METER: Mutex<Meter> = Mutex::new(Meter {
    output: Output::Check,
    diagnostics: None,
    attempt: 0,
    header: None,
    started: None,
    latest: None,
    init: None,
    init_generated: None,
    paused: None,
});

impl Meter {
    fn clear_search(&mut self) {
        // a short attempt may end before the reporter wakes. Keep its identity
        // and destination until the next attempt or the final report
        *self = Self {
            output: self.output,
            diagnostics: self.diagnostics.take(),
            attempt: self.attempt,
            header: self.header.take(),
            ..Self::default()
        };
    }

    fn pending_restart(&self, reported: Option<u64>) -> Option<String> {
        if reported? == self.attempt {
            return None;
        }
        let header = self.header.as_ref()?;
        header.notice(true, header.reason())
    }

    fn start(&mut self, header: Header) {
        self.clear_search();
        self.attempt = self.attempt.saturating_add(1);
        self.header = Some(header);
        self.started = Some(Instant::now());
    }
}

fn meter() -> MutexGuard<'static, Meter> {
    METER.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether a reporter wants counts, so the runner should be asked for its lines
pub fn active() -> bool {
    meter().diagnostics.is_some()
}

/// Send search diagnostics to the same writer as progress. A caller reading stdout
/// first may leave stderr full until it gets the verdict
pub(crate) fn diagnostic(message: impl Into<String>) {
    let message = message.into();
    let sender = meter().diagnostics.clone();
    if let Some(sender) = sender {
        let _ = sender.send(message);
    } else {
        eprintln!("warpspec: {message}");
    }
}

/// The CLI that owns progress and the partial counts on interruption
#[derive(Clone, Copy, Default)]
pub enum Output {
    #[default]
    Check,
    Tlc,
    Tool,
}

/// One interpreter attempt, with its own clock and initial counts even after a restart
pub struct Interpreter {
    last: Option<(Instant, u64)>,
}

impl Interpreter {
    pub fn start(header: Header) -> Self {
        meter().start(header);
        Self { last: None }
    }

    pub fn record(&mut self, counts: warpspec_interp::Progress) {
        let warpspec_interp::Progress {
            depth,
            generated,
            distinct,
            queue,
            workers,
        } = counts;
        // a chain can start a new level on every step. Always retain Init's exact totals
        let now = Instant::now();
        if self.last.is_some_and(|(time, previous)| {
            !(previous == 0 && depth == 1) && now - time < Duration::from_millis(10)
        }) {
            return;
        }
        self.last = Some((now, depth));
        let mut m = meter();
        if let Some(header) = &mut m.header {
            header.threads = Some(workers as usize);
        }
        #[cfg(unix)]
        interrupt::publish(m.output, depth, generated, distinct, queue);
        record_in(
            &mut m,
            Snapshot::Bfs {
                depth,
                generated,
                distinct,
                queue,
                init: None,
                init_generated: None,
            },
        );
    }
}

impl Drop for Interpreter {
    fn drop(&mut self) {
        #[cfg(unix)]
        interrupt::clear();
        meter().clear_search();
    }
}

/// Notes that a search starts, with what the check knows about itself then. A search that
/// starts again where it ran (a counterexample's replay) keeps its clock; one that moved to
/// another backend or device, such as the CPU after the GPU could not load the model, starts
/// over, its counts and clock with it
pub fn search_starts(draft: &Draft) {
    let mut m = meter();
    if m.diagnostics.is_none() {
        return;
    }
    let header = Header::of(draft);
    let same = m.header.as_ref().is_some_and(|h| h.runs_where(&header));
    if !same {
        m.start(header);
    }
}

/// Moves the search's clock on by `d`, time the check spent on something other than the
/// search after it started the clock, such as installing the model's code for drivers running
/// in this process, so neither the first report's delay nor a rate counts it
pub fn not_searching(d: Duration) {
    let mut m = meter();
    if let Some(s) = &mut m.started {
        *s += d;
    }
}

/// Notes that the search stands still while its counterexample is built
pub(crate) fn pause() {
    let mut m = meter();
    if m.diagnostics.is_some() {
        m.paused.get_or_insert_with(Instant::now);
    }
}

fn record(s: Snapshot) {
    record_in(&mut meter(), s);
}

fn record_in(m: &mut Meter, mut s: Snapshot) {
    if m.diagnostics.is_none() {
        return;
    }
    // a count after a pause is a search going on, whose clock leaves the pause out
    if let Some(p) = m.paused.take()
        && let Some(started) = &mut m.started
    {
        *started += p.elapsed();
    }
    m.started.get_or_insert_with(Instant::now);
    if let Snapshot::Bfs {
        depth,
        generated,
        distinct,
        init,
        init_generated,
        ..
    } = &mut s
    {
        // as level 1 starts, every distinct and generated state is from Init
        if *depth == 1 && m.init.is_none() {
            m.init = Some(*distinct);
            m.init_generated = Some(*generated);
        }
        *init = init.or(m.init);
        *init_generated = init_generated.or(m.init_generated);
    }
    m.latest = Some(s);
}

fn record_bfs(depth: u64, generated: u64, distinct: u64, queue: u64) {
    record(Snapshot::Bfs {
        depth,
        generated,
        distinct,
        queue,
        init: None,
        init_generated: None,
    });
}

/// The counts of the last level a breadth-first search started, which an in-process GPU
/// search that stops on a failure reports as where it stopped
pub fn last_level() -> Option<BfsTotals> {
    match meter().latest {
        Some(Snapshot::Bfs {
            depth,
            generated,
            distinct,
            queue,
            init,
            init_generated,
        }) => Some(BfsTotals {
            depth,
            generated,
            distinct,
            queue,
            init: init
                .zip(init_generated)
                .map(|(distinct, generated)| InitTotals {
                    distinct,
                    generated,
                }),
        }),
        _ => None,
    }
}

/// The hook an in-process GPU search calls as each level starts, when a reporter is running
pub fn gpu_hook() -> Option<fn(u64, u64, u64, u64)> {
    active().then_some(record_bfs as fn(u64, u64, u64, u64))
}

/// Takes a count from drivers running in this process (`zero_rustc::inproc`), as
/// [`runner_line`] takes one a runner child writes
pub fn from_drivers(e: warpspec_host::progress::Event) {
    use warpspec_host::progress::{Event, Snapshot as Host};
    let s = match e {
        Event::Paused => return pause(),
        Event::Count(s) => s,
    };
    record(match s {
        Host::Bfs {
            depth,
            generated,
            distinct,
            queue,
            init,
            init_generated,
        } => Snapshot::Bfs {
            depth,
            generated,
            distinct,
            queue,
            init,
            init_generated,
        },
        Host::Dfid {
            depth,
            generated,
            distinct,
            init,
        } => Snapshot::Dfid {
            depth,
            generated,
            distinct,
            init: Some(init),
        },
        Host::Simulate { generated, traces } => Snapshot::Simulate { generated, traces },
    });
}

/// Takes a line of the runner's stderr: a progress line is recorded and consumed (true), and
/// any other line is left for the runner's log (false)
pub fn runner_line(line: &str) -> bool {
    let Some(rest) = line.strip_prefix(RUNNER_PREFIX) else {
        return false;
    };
    let rest = rest.trim_end();
    if let Ok(s) = serde_json::from_str::<Snapshot>(rest) {
        record(s);
    } else if serde_json::from_str::<serde_json::Value>(rest).is_ok_and(|v| v["kind"] == "paused") {
        pause();
    }
    true
}

/// Shows the latest counts
pub trait Render: Send {
    /// Shows `snap`, `elapsed` into the search, `since` the previous call (the search's
    /// start before the first) during which `prev` was the latest count
    fn render(&mut self, header: &Header, snap: &Snapshot, tick: &Tick);
    /// Explains any restart since the last visible counts before the final report
    fn finish(&mut self, restart: Option<String>);
}

/// When a report is shown, relative to the one before it
pub struct Tick {
    /// A confirmed handoff, once per search
    pub notice: Option<String>,
    /// Time since the search started
    pub elapsed: Duration,
    /// Time since the previous report, or since the search started
    pub since: Duration,
    /// States generated at the previous report, 0 before the first
    pub prev_generated: u64,
    pub prev_distinct: u64,
}

/// How often a reporter shows progress: first `first` into the search, then every `every`
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cadence {
    pub first: Duration,
    pub every: Duration,
}

impl Cadence {
    /// `default`, or both delays set to `WARPSPEC_PROGRESS_INTERVAL` seconds when it holds a
    /// positive number
    pub fn from_env(default: Cadence) -> Cadence {
        Self::with_override(default, std::env::var(INTERVAL_ENV).ok().as_deref())
    }

    fn with_override(default: Cadence, var: Option<&str>) -> Cadence {
        match var.and_then(|v| v.trim().parse::<f64>().ok()) {
            Some(s) if s.is_finite() && s > 0.0 => {
                let d = Duration::from_secs_f64(s);
                Cadence { first: d, every: d }
            }
            _ => default,
        }
    }

    /// A new search or its first counts may arrive before the next scheduled report
    fn wait(self, remaining: Option<Duration>) -> Duration {
        let poll = MAX_POLL.min(self.first).min(self.every);
        // always sleep, even if rendering overran the interval or it rounded to zero
        remaining
            .unwrap_or(poll)
            .min(poll)
            .max(Duration::from_micros(1))
    }
}

/// Runs the background thread that shows progress, until it drops
pub struct Reporter {
    done: Receiver<()>,
    thread: Option<JoinHandle<()>>,
}

/// Longest wait to notice a change of search
const MAX_POLL: Duration = Duration::from_millis(100);
/// How long dropping a reporter waits for its thread's last write before leaving it behind
const FINISH_WAIT: Duration = Duration::from_millis(500);

impl Reporter {
    pub fn start(mut render: Box<dyn Render>, cadence: Cadence, output: Output) -> Self {
        let (sender, diagnostics) = mpsc::channel();
        let (finished, done) = mpsc::channel();
        *meter() = Meter {
            output,
            diagnostics: Some(sender),
            ..Meter::default()
        };
        let clear = if std::io::stderr().is_terminal() {
            "\r\x1b[2K"
        } else {
            ""
        };
        let thread = std::thread::Builder::new()
            .name("progress".into())
            .spawn(move || {
                let mut due: Option<Instant> = None;
                let mut last: Option<(Instant, u64, u64)> = None;
                let mut reported = None;
                let mut notified = false;
                loop {
                    let wait =
                        cadence.wait(due.map(|d| d.saturating_duration_since(Instant::now())));
                    match diagnostics.recv_timeout(wait) {
                        Ok(message) => {
                            let mut err = crate::zero_rustc::inproc::own_stderr();
                            let _ = writeln!(err, "{clear}warpspec: {message}");
                            continue;
                        }
                        Err(RecvTimeoutError::Disconnected) => break,
                        Err(RecvTimeoutError::Timeout) => {}
                    }
                    let (attempt, header, started, latest, paused) = {
                        let m = meter();
                        (
                            m.attempt,
                            m.header.clone(),
                            m.started,
                            m.latest,
                            m.paused.is_some(),
                        )
                    };
                    let Some(started) = started else {
                        due = None;
                        continue;
                    };
                    let restarted = reported.is_some_and(|previous| previous != attempt);
                    if restarted {
                        last = None;
                        due = None;
                        notified = false;
                    }
                    // the stopped search's counts are not progress while its trace is built
                    if paused {
                        due = None;
                        continue;
                    }
                    let first = started + cadence.first;
                    let now = Instant::now();
                    // the clock may have moved on since a wait was set (`not_searching`)
                    if now < first {
                        due = Some(first);
                        continue;
                    }
                    if due.is_some_and(|d| now < d) {
                        continue;
                    }
                    let Some(snap) = latest else {
                        due = None;
                        continue;
                    };
                    let header = header.unwrap_or_else(|| Header::of(&Draft::new(None)));
                    let reason = header.reason().filter(|_| !notified);
                    notified |= reason.is_some();
                    let notice = header.notice(restarted, reason);
                    reported = Some(attempt);
                    let (since_at, prev_generated, prev_distinct) = last.unwrap_or((started, 0, 0));
                    let distinct = match snap {
                        Snapshot::Bfs { distinct, .. } | Snapshot::Dfid { distinct, .. } => {
                            distinct
                        }
                        Snapshot::Simulate { .. } => 0,
                    };
                    render.render(
                        &header,
                        &snap,
                        &Tick {
                            notice,
                            elapsed: now - started,
                            since: now - since_at,
                            prev_generated,
                            prev_distinct,
                        },
                    );
                    last = Some((now, snap.generated(), distinct));
                    due = Some(now + cadence.every);
                }
                let restart = meter().pending_restart(reported);
                render.finish(restart);
                let _ = finished.send(());
            })
            .ok();
        Self { done, thread }
    }
}

impl Drop for Reporter {
    fn drop(&mut self) {
        let Some(handle) = self.thread.take() else {
            *meter() = Meter::default();
            return;
        };
        // disconnect after the last diagnostic, leaving the restart information
        // available until the writer has finished
        meter().diagnostics = None;
        // a write to a pipe no one drains blocks the thread for good, so the report must not
        // wait on it: past the deadline the thread is left to the process's exit
        if self.done.recv_timeout(FINISH_WAIT).is_ok() {
            let _ = handle.join();
        }
        *meter() = Meter::default();
    }
}

/// `warpspec check`'s progress on stderr: on a terminal one line redrawn in place and erased
/// before the report, otherwise one line a report
pub struct Human {
    tty: bool,
    drawn: bool,
}

impl Human {
    /// The renderer and its cadence for this process's stderr
    pub fn for_stderr() -> (Box<dyn Render>, Cadence) {
        let tty = std::io::stderr().is_terminal();
        let every = if tty {
            Duration::from_secs(1)
        } else {
            Duration::from_secs(10)
        };
        let cadence = Cadence::from_env(Cadence {
            first: Duration::from_secs(2),
            every,
        });
        (Box::new(Human { tty, drawn: false }), cadence)
    }

    fn clear_and_notify(&self, err: &mut dyn Write, notice: Option<&str>) {
        if self.tty && self.drawn {
            let _ = write!(err, "\r\x1b[2K");
        }
        if let Some(notice) = notice {
            let _ = writeln!(err, "warpspec: note: {notice}");
        }
    }
}

impl Render for Human {
    fn render(&mut self, header: &Header, snap: &Snapshot, tick: &Tick) {
        let mut line = human_line(snap, tick);
        if let Some(cpu) = header.cpu_backend {
            line.push_str(&format!(" [{cpu}]"));
        }
        // drivers running in this process hold descriptor 2 meanwhile
        let mut err = crate::zero_rustc::inproc::own_stderr();
        if tick.notice.is_some() {
            self.clear_and_notify(&mut err, tick.notice.as_deref());
        }
        let _ = if self.tty {
            // \r and erase-line redraw the one line in place
            write!(err, "\r\x1b[2K{line}")
        } else {
            writeln!(err, "{line}")
        };
        let _ = err.flush();
        self.drawn = true;
    }

    fn finish(&mut self, restart: Option<String>) {
        if (self.tty && self.drawn) || restart.is_some() {
            let mut err = crate::zero_rustc::inproc::own_stderr();
            self.clear_and_notify(&mut err, restart.as_deref());
            let _ = err.flush();
        }
    }
}

/// One line of progress for people
pub fn human_line(snap: &Snapshot, tick: &Tick) -> String {
    let per_s = |now: u64, prev: u64| {
        let s = tick.since.as_secs_f64();
        if s > 0.0 {
            now.saturating_sub(prev) as f64 / s
        } else {
            0.0
        }
    };
    let rate = per_s(snap.generated(), tick.prev_generated);
    let elapsed = clock(tick.elapsed);
    match *snap {
        Snapshot::Bfs {
            depth,
            generated,
            distinct,
            queue,
            ..
        } => format!(
            "progress: depth {depth}, {} states generated, {} distinct, {} on queue ({} states/s, {elapsed})",
            grouped(generated),
            grouped(distinct),
            grouped(queue),
            si(rate)
        ),
        Snapshot::Dfid {
            depth,
            generated,
            distinct,
            ..
        } => format!(
            "progress: behaviors of up to {depth} states, {} states generated, {} distinct ({} states/s, {elapsed})",
            grouped(generated),
            grouped(distinct),
            si(rate)
        ),
        Snapshot::Simulate { generated, traces } => format!(
            "progress: {} behaviors, {} states generated ({} states/s, {elapsed})",
            grouped(traces),
            grouped(generated),
            si(rate)
        ),
    }
}

/// `n` with commas between groups of three digits, as TLC prints counts
pub fn grouped(n: u64) -> String {
    let digits = n.to_string();
    let mut out = String::with_capacity(digits.len() + digits.len() / 3);
    for (i, c) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn si(r: f64) -> String {
    match r {
        r if r >= 1e9 => format!("{:.2}G", r / 1e9),
        r if r >= 1e6 => format!("{:.1}M", r / 1e6),
        r if r >= 1e3 => format!("{:.1}K", r / 1e3),
        r => format!("{r:.0}"),
    }
}

/// `elapsed` as `m:ss`, or `h:mm:ss` past an hour
fn clock(elapsed: Duration) -> String {
    let s = elapsed.as_secs();
    match s / 3600 {
        0 => format!("{}:{:02}", s / 60, s % 60),
        h => format!("{h}:{:02}:{:02}", (s / 60) % 60, s % 60),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_an_unreported_attempt_needs_a_restart_at_finish() {
        let mut meter = Meter::default();
        let mut header = Header::of(&Draft::new(None));
        header.cpu_backend = Some(CpuBackend::Interp);
        meter.start(header.clone());
        let reported = Some(meter.attempt);
        meter.clear_search();
        assert_eq!(meter.pending_restart(reported), None);

        // neither of these attempts published a tick. Only the last one owns the totals
        header.cpu_backend = Some(CpuBackend::Jit);
        meter.start(header.clone());
        header.cpu_backend = Some(CpuBackend::Interp);
        header.reason = Some(Arc::new(OnceLock::from(
            "the encoding overflowed".to_string(),
        )));
        meter.start(header);
        meter.clear_search();
        assert_eq!(
            meter.pending_restart(reported).as_deref(),
            Some(
                "Search restarted on the interpreter because the encoding overflowed. Counts start again at Init."
            )
        );
        assert_eq!(meter.pending_restart(None), None);
        assert_eq!(meter.pending_restart(Some(meter.attempt)), None);
    }

    #[test]
    fn restart_names_the_device_or_backend_and_gives_the_reason_once() {
        let mut header = Header::of(&Draft::new(None));
        header.backend = Some("cuda");
        header.device = Some("NVIDIA A100".into());
        assert_eq!(
            header.notice(true, None).as_deref(),
            Some("Search restarted on NVIDIA A100. Counts start again at Init.")
        );
        header.device = None;
        assert_eq!(
            header.notice(true, None).as_deref(),
            Some("Search restarted on cuda. Counts start again at Init.")
        );
        header.backend = Some("cpu");
        header.cpu_backend = Some(CpuBackend::Interp);
        assert_eq!(
            header
                .notice(true, Some("the state encoding overflowed"))
                .as_deref(),
            Some(
                "Search restarted on the interpreter because the state encoding overflowed. Counts start again at Init."
            )
        );
    }

    #[test]
    fn runner_lines_are_parsed_and_others_left_alone() {
        assert!(!runner_line("checker error: table full"));
        assert!(runner_line("warpspec-progress not json"));
        let s: Snapshot = serde_json::from_str(
            r#"{"kind":"bfs","depth":3,"generated":10,"distinct":7,"queue":2}"#,
        )
        .unwrap();
        assert_eq!(
            s,
            Snapshot::Bfs {
                depth: 3,
                generated: 10,
                distinct: 7,
                queue: 2,
                init: None,
                init_generated: None,
            }
        );
        let s: Snapshot =
            serde_json::from_str(r#"{"kind":"simulate","generated":5,"traces":1}"#).unwrap();
        assert_eq!(
            s,
            Snapshot::Simulate {
                generated: 5,
                traces: 1
            }
        );
    }

    #[test]
    fn counts_group_as_tlc_prints_them() {
        assert_eq!(grouped(0), "0");
        assert_eq!(grouped(999), "999");
        assert_eq!(grouped(1000), "1,000");
        assert_eq!(grouped(11_513_569), "11,513,569");
    }

    #[test]
    fn polling_respects_short_intervals_and_earlier_deadlines() {
        let default = Cadence {
            first: Duration::from_secs(2),
            every: Duration::from_secs(10),
        };
        assert_eq!(default.wait(None), Duration::from_millis(100));
        let short = Cadence::with_override(default, Some("0.005"));
        // no deadline until a search has counts, or a stale deadline from its predecessor
        assert_eq!(short.wait(None), Duration::from_millis(5));
        assert_eq!(short.wait(Some(default.every)), Duration::from_millis(5));
        let sooner = Duration::from_millis(2);
        assert_eq!(short.wait(Some(sooner)), sooner);
        assert!(!short.wait(Some(Duration::ZERO)).is_zero());
    }

    #[test]
    fn the_interval_variable_overrides_both_delays() {
        let d = Cadence {
            first: Duration::from_secs(3),
            every: Duration::from_secs(60),
        };
        assert_eq!(Cadence::with_override(d, None), d);
        assert_eq!(Cadence::with_override(d, Some("nope")), d);
        assert_eq!(Cadence::with_override(d, Some("0")), d);
        let half = Duration::from_millis(500);
        assert_eq!(
            Cadence::with_override(d, Some("0.5")),
            Cadence {
                first: half,
                every: half
            }
        );
    }

    #[test]
    fn human_lines_name_the_counts_and_the_rate() {
        let tick = Tick {
            notice: None,
            elapsed: Duration::from_secs(75),
            since: Duration::from_secs(2),
            prev_generated: 1000,
            prev_distinct: 0,
        };
        let line = human_line(
            &Snapshot::Bfs {
                depth: 7,
                generated: 5000,
                distinct: 1234,
                queue: 56,
                init: Some(1),
                init_generated: None,
            },
            &tick,
        );
        assert_eq!(
            line,
            "progress: depth 7, 5,000 states generated, 1,234 distinct, 56 on queue (2.0K states/s, 1:15)"
        );
    }
}
