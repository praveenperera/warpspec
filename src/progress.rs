//! Live progress while a long search runs
//!
//! The searches publish what they have counted into one meter for the process: the drivers
//! running in this process through `warpspec_host::progress`'s hook ([`from_drivers`]), the
//! rustc runner as `warpspec-progress {...}` lines on its stderr ([`runner_line`]), and the
//! interpreter through [`Interpreter`], which also reports within a wide level. A search that
//! ended pauses the meter, so no report shows its counts as if it still ran while its trace
//! is built or its finalizers run. While a [`Reporter`] lives, a background thread reads the
//! meter on its own schedule and hands the latest counts to a [`Render`]: [`Human`] lines on
//! stderr for `warpspec check`, or TLC's progress messages for `warpspec tlc`
//!
//! Counts are no part of an answer: a check that stops after a report has no totals

#[cfg(unix)]
pub(crate) mod interrupt;

use std::io::{IsTerminal, Write};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use warpspec_host::progress::{Event, Snapshot};

/// The variable that overrides how often progress is shown, in seconds
pub(crate) const INTERVAL_ENV: &str = "WARPSPEC_PROGRESS_INTERVAL";

/// What runs the search a report is about
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Search {
    /// `interpreter`, `Cranelift JIT` or `rustc runner`
    pub engine: &'static str,
    /// Why it runs in place of the engine the check would have used
    pub reason: Option<String>,
}

impl Search {
    /// What a report says of a search that starts after one it already showed
    fn restarted(&self) -> String {
        let cause = match &self.reason {
            Some(why) => format!(" because {why}"),
            None => String::new(),
        };
        format!(
            "Search restarted on the {}{cause}. Counts start again at Init.",
            self.engine
        )
    }

    /// What the first report says of a search another engine left to it
    fn fallback(&self) -> Option<String> {
        let why = self.reason.as_ref()?;
        Some(format!(
            "The search runs on the {} because {why}.",
            self.engine
        ))
    }
}

/// The counts as a depth-first search starts exploring behaviors of `depth` states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Deepening {
    pub depth: u64,
    pub generated: u64,
    pub distinct: u64,
}

/// The process's meter
struct Meter {
    /// Where a [`Reporter`]'s thread takes notes, while one lives
    notes: Option<Sender<String>>,
    /// Counts the searches started, so a report knows when its counts start again
    attempt: u64,
    search: Option<Search>,
    /// When the search gave its first count
    started: Option<Instant>,
    latest: Option<Snapshot>,
    /// Distinct and generated initial states, once a breadth-first search started level 1
    init: Option<(u64, u64)>,
    /// Every level a depth-first search started
    deepened: Vec<Deepening>,
    /// Since when the search has stood still
    paused: Option<Instant>,
}

impl Meter {
    const fn new() -> Self {
        Self {
            notes: None,
            attempt: 0,
            search: None,
            started: None,
            latest: None,
            init: None,
            deepened: Vec::new(),
            paused: None,
        }
    }

    fn start(&mut self, search: Search) {
        *self = Self {
            notes: self.notes.take(),
            attempt: self.attempt + 1,
            search: Some(search),
            ..Self::new()
        };
    }

    fn record(&mut self, mut s: Snapshot) {
        if self.notes.is_none() {
            return;
        }
        // a count after a pause is a search going on, whose clock leaves the pause out
        if let Some(p) = self.paused.take()
            && let Some(started) = &mut self.started
        {
            *started += p.elapsed();
        }
        self.started.get_or_insert_with(Instant::now);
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
            let told = init.zip(*init_generated);
            if let Some(totals) = told.or((*depth == 1).then_some((*distinct, *generated))) {
                self.init.get_or_insert(totals);
            }
            (*init, *init_generated) = self.init.unzip();
        }
        if let Snapshot::Dfid {
            depth,
            generated,
            distinct,
            ..
        } = s
            && self.deepened.last().is_none_or(|last| last.depth < depth)
        {
            self.deepened.push(Deepening {
                depth,
                generated,
                distinct,
            });
        }
        self.latest = Some(s);
    }
}

static METER: Mutex<Meter> = Mutex::new(Meter::new());

fn meter() -> MutexGuard<'static, Meter> {
    METER.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether a reporter wants counts, so a runner should be asked for its lines
pub(crate) fn active() -> bool {
    meter().notes.is_some()
}

/// Notes that `search` starts at Init, which leaves the counts before it behind
pub(crate) fn search_starts(search: Search) {
    meter().start(search);
}

/// Takes the levels the last search started, if it deepened and a reporter took its counts
pub(crate) fn take_deepened() -> Vec<Deepening> {
    std::mem::take(&mut meter().deepened)
}

/// Notes that the search stands still or ended, so its counts are no progress
pub(crate) fn pause() {
    #[cfg(unix)]
    interrupt::clear();
    let mut m = meter();
    if m.notes.is_some() {
        m.paused.get_or_insert_with(Instant::now);
    }
}

/// Takes a count from drivers running in this process, as [`runner_line`] takes one a runner
/// child writes
fn from_drivers(e: Event) {
    match e {
        Event::Paused => pause(),
        Event::Count(s) => meter().record(s),
    }
}

/// The host's drivers publishing to the meter, until this drops
pub(crate) struct Drivers(());

/// Takes the counts of drivers about to run in this process, when a reporter wants them
pub(crate) fn drivers() -> Option<Drivers> {
    active().then(|| {
        warpspec_host::progress::reset();
        warpspec_host::progress::set_hook(Some(from_drivers));
        Drivers(())
    })
}

impl Drop for Drivers {
    fn drop(&mut self) {
        warpspec_host::progress::set_hook(None);
        pause();
    }
}

/// Takes a line of a runner's stderr: a progress line is recorded and consumed (true), and
/// any other is left for the runner's log (false)
pub(crate) fn runner_line(line: &str) -> bool {
    match Event::parse(line) {
        Some(Some(event)) => from_drivers(event),
        Some(None) => {}
        None => return false,
    }
    true
}

/// The interpreter's search, whose counts a SIGTERM reports as it stops
pub(crate) struct Interpreter {
    last: Option<(Instant, u64)>,
    /// Distinct initial states, once a depth-first search started its first level
    roots: Option<u64>,
    deepens: bool,
    #[cfg(unix)]
    _signal: Option<interrupt::Guard>,
}

impl Interpreter {
    /// `tlc` is `warpspec tlc`'s message form, framed under `-tool`, and `deepens` a
    /// depth-first search
    pub(crate) fn start(tlc: Option<bool>, deepens: bool) -> Self {
        #[cfg(not(unix))]
        let _ = tlc;
        Self {
            last: None,
            roots: None,
            deepens,
            #[cfg(unix)]
            _signal: active().then(|| interrupt::Guard::new(tlc)),
        }
    }

    pub(crate) fn record(&mut self, counts: &warpspec_interp::Progress) {
        let &warpspec_interp::Progress {
            depth,
            generated,
            distinct,
            queue,
            ..
        } = counts;
        // a chain can start a new level on every step. Always retain Init's exact totals
        // and every level of a depth-first search, which TLC reports
        let level = self.deepens && depth > 0;
        let now = Instant::now();
        if self.last.is_some_and(|(time, previous)| {
            !level && !(previous == 0 && depth == 1) && now - time < Duration::from_millis(1)
        }) {
            return;
        }
        self.last = Some((now, depth));
        #[cfg(unix)]
        if let Some(signal) = &self._signal {
            signal.publish(depth, generated, distinct, queue);
        }
        meter().record(if level {
            Snapshot::Dfid {
                depth,
                generated,
                distinct,
                init: *self.roots.get_or_insert(distinct),
            }
        } else {
            Snapshot::Bfs {
                depth,
                generated,
                distinct,
                queue,
                init: None,
                init_generated: None,
            }
        });
    }
}

impl Drop for Interpreter {
    fn drop(&mut self) {
        pause();
    }
}

/// When a report is shown, relative to the one before it
pub(crate) struct Tick {
    /// Why the counts start again, or run where they do, once per search
    pub notice: Option<String>,
    /// Time since the search's first count
    pub elapsed: Duration,
    /// Time since the previous report, or since the first count
    pub since: Duration,
    /// States generated and distinct states found at the previous report, 0 before the first
    pub previous: (u64, u64),
}

impl Tick {
    /// States generated and distinct states found a second since the previous report
    pub fn rates(&self, s: &Snapshot) -> (f64, f64) {
        let (generated, distinct) = totals(s);
        let seconds = self.since.as_secs_f64();
        let rate = |now: u64, before: u64| match seconds > 0. {
            true => now.saturating_sub(before) as f64 / seconds,
            false => 0.,
        };
        (
            rate(generated, self.previous.0),
            rate(distinct, self.previous.1),
        )
    }
}

fn totals(s: &Snapshot) -> (u64, u64) {
    match *s {
        Snapshot::Bfs {
            generated,
            distinct,
            ..
        }
        | Snapshot::Dfid {
            generated,
            distinct,
            ..
        } => (generated, distinct),
        Snapshot::Simulate { generated, .. } => (generated, 0),
    }
}

/// Shows the latest counts
pub(crate) trait Render: Send {
    fn render(&mut self, search: &Search, counts: &Snapshot, tick: &Tick);
    /// Shows a message that is no count
    fn note(&mut self, text: &str);
    /// Ends the reports, first with why the counts since the last one start again
    fn finish(&mut self, restart: Option<String>);
}

/// How often a reporter shows progress: first `first` into the search, then every `every`
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Cadence {
    pub first: Duration,
    pub every: Duration,
}

impl Cadence {
    /// `default`, or both delays set to `WARPSPEC_PROGRESS_INTERVAL` seconds when it holds a
    /// positive number
    pub fn from_env(default: Self) -> Self {
        Self::with_override(default, std::env::var(INTERVAL_ENV).ok().as_deref())
    }

    fn with_override(default: Self, var: Option<&str>) -> Self {
        let seconds = var.and_then(|v| v.trim().parse::<f64>().ok());
        match seconds.and_then(|s| Duration::try_from_secs_f64(s).ok()) {
            Some(d) if !d.is_zero() => Self { first: d, every: d },
            _ => default,
        }
    }

    /// A new search or its first counts may arrive before the next scheduled report
    fn wait(self, remaining: Option<Duration>) -> Duration {
        let poll = MAX_POLL.min(self.first).min(self.every);
        // always sleep, even if rendering overran the interval
        remaining
            .unwrap_or(poll)
            .min(poll)
            .max(Duration::from_micros(1))
    }
}

/// Runs the background thread that shows progress, until it drops
pub(crate) struct Reporter {
    /// How long into a search its first report comes
    first: Duration,
    done: Receiver<()>,
    thread: Option<JoinHandle<()>>,
}

/// Longest wait to notice a change of search
const MAX_POLL: Duration = Duration::from_millis(100);
/// How long dropping a reporter waits for its thread's last write before leaving it behind
const FINISH_WAIT: Duration = Duration::from_millis(500);

/// What the reporter's thread showed last
#[derive(Default)]
struct Shown {
    attempt: Option<u64>,
    /// The attempt whose fallback reason a report already gave
    explained: Option<u64>,
    last: Option<(Instant, (u64, u64))>,
    due: Option<Instant>,
}

impl Shown {
    /// Shows the meter's counts if a report is due
    fn poll(&mut self, render: &mut dyn Render, cadence: Cadence) {
        let (attempt, search, started, latest, paused) = {
            let m = meter();
            (
                m.attempt,
                m.search.clone(),
                m.started,
                m.latest,
                m.paused.is_some(),
            )
        };
        let (Some(search), Some(started), Some(counts), false) = (search, started, latest, paused)
        else {
            self.due = None;
            return;
        };
        let restarted = self.attempt.is_some_and(|a| a != attempt);
        if restarted {
            self.last = None;
        }
        let now = Instant::now();
        let due = match (self.last, self.due) {
            (None, _) | (_, None) => started + cadence.first,
            (Some(_), Some(due)) => due,
        };
        self.due = Some(due);
        if now < due {
            return;
        }
        let notice = if restarted {
            Some(search.restarted())
        } else if self.explained == Some(attempt) {
            None
        } else {
            search.fallback()
        };
        (self.attempt, self.explained) = (Some(attempt), Some(attempt));
        let (since, previous) = self.last.unwrap_or((started, (0, 0)));
        let tick = Tick {
            notice,
            elapsed: now - started,
            since: now - since,
            previous,
        };
        render.render(&search, &counts, &tick);
        self.last = Some((now, totals(&counts)));
        self.due = Some(now + cadence.every);
    }
}

impl Reporter {
    pub(crate) fn start(mut render: Box<dyn Render>, cadence: Cadence) -> Self {
        let (sender, notes) = mpsc::channel::<String>();
        let (finished, done) = mpsc::channel();
        {
            let mut m = meter();
            *m = Meter {
                notes: Some(sender),
                attempt: m.attempt,
                ..Meter::new()
            };
        }
        let thread = std::thread::Builder::new()
            .name("progress".into())
            .spawn(move || {
                let mut shown = Shown::default();
                loop {
                    let until = |due: Instant| due.saturating_duration_since(Instant::now());
                    match notes.recv_timeout(cadence.wait(shown.due.map(until))) {
                        Ok(note) => render.note(&note),
                        Err(RecvTimeoutError::Timeout) => shown.poll(&mut *render, cadence),
                        Err(RecvTimeoutError::Disconnected) => break,
                    }
                }
                // the totals that follow a report are the last search's own
                let restart = {
                    let m = meter();
                    let unseen = shown.attempt.is_some_and(|a| a != m.attempt);
                    m.search.as_ref().filter(|_| unseen).map(Search::restarted)
                };
                render.finish(restart);
                let _ = finished.send(());
            })
            .ok();
        Self {
            first: cadence.first,
            done,
            thread,
        }
    }

    pub(crate) fn first(&self) -> Duration {
        self.first
    }

    /// Shows `text` before the reports end. A caller that reads stdout first may leave stderr
    /// full, which then holds back only this and not the report
    pub(crate) fn note(&self, text: String) {
        if let Some(notes) = &meter().notes {
            let _ = notes.send(text);
        }
    }
}

impl Drop for Reporter {
    fn drop(&mut self) {
        // disconnecting ends the thread, which still reads what search ran last
        meter().notes = None;
        if let Some(handle) = self.thread.take() {
            // a write to a pipe no one drains blocks the thread for good, so the report does
            // not wait on it: past the deadline the thread is left to the process's exit
            if self.done.recv_timeout(FINISH_WAIT).is_ok() {
                let _ = handle.join();
            }
        }
    }
}

/// `warpspec check`'s progress on stderr: on a terminal one line redrawn in place and erased
/// before the report, otherwise one line a report
pub(crate) struct Human {
    tty: bool,
    drawn: bool,
}

impl Human {
    /// The renderer and its cadence for this process's stderr
    pub(crate) fn for_stderr() -> (Box<dyn Render>, Cadence) {
        let tty = std::io::stderr().is_terminal();
        let cadence = Cadence::from_env(Cadence {
            first: Duration::from_secs(2),
            every: Duration::from_secs(if tty { 1 } else { 10 }),
        });
        (Box::new(Self { tty, drawn: false }), cadence)
    }

    /// `text` on a line of its own, over the line drawn in place
    fn line(&mut self, text: Option<&str>) {
        let mut err = std::io::stderr().lock();
        if std::mem::take(&mut self.drawn) {
            let _ = write!(err, "\r\x1b[2K");
        }
        if let Some(text) = text {
            let _ = writeln!(err, "{text}");
        }
        let _ = err.flush();
    }
}

impl Render for Human {
    fn render(&mut self, search: &Search, counts: &Snapshot, tick: &Tick) {
        if let Some(notice) = &tick.notice {
            self.line(Some(&format!("note: {notice}")));
        }
        let line = format!("{} [{}]", human_line(counts, tick), search.engine);
        if self.tty {
            // \r and erase-line redraw the one line in place
            let mut err = std::io::stderr().lock();
            let _ = write!(err, "\r\x1b[2K{line}");
            let _ = err.flush();
            self.drawn = true;
        } else {
            self.line(Some(&line));
        }
    }

    fn note(&mut self, text: &str) {
        self.line(Some(text));
    }

    fn finish(&mut self, restart: Option<String>) {
        self.line(restart.map(|r| format!("note: {r}")).as_deref());
    }
}

/// One line of progress for people
fn human_line(counts: &Snapshot, tick: &Tick) -> String {
    let rate = si(tick.rates(counts).0);
    let elapsed = clock(tick.elapsed);
    match *counts {
        Snapshot::Bfs {
            depth,
            generated,
            distinct,
            queue,
            ..
        } => format!(
            "progress: depth {depth}, {} states generated, {} distinct, {} on queue ({rate} states/s, {elapsed})",
            grouped(generated),
            grouped(distinct),
            grouped(queue),
        ),
        Snapshot::Dfid {
            depth,
            generated,
            distinct,
            ..
        } => format!(
            "progress: behaviors of up to {depth} states, {} states generated, {} distinct ({rate} states/s, {elapsed})",
            grouped(generated),
            grouped(distinct),
        ),
        Snapshot::Simulate {
            generated, traces, ..
        } => format!(
            "progress: {} behaviors, {} states generated ({rate} states/s, {elapsed})",
            grouped(traces),
            grouped(generated),
        ),
    }
}

/// `n` with commas between groups of three digits, as TLC prints counts
pub(crate) fn grouped(n: u64) -> String {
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

    fn bfs(depth: u64, generated: u64) -> Snapshot {
        Snapshot::Bfs {
            depth,
            generated,
            distinct: 1234,
            queue: 56,
            init: None,
            init_generated: None,
        }
    }

    #[test]
    fn a_new_search_forgets_the_counts_before_it() {
        let (notes, _receiver) = mpsc::channel();
        let mut meter = Meter {
            notes: Some(notes),
            ..Meter::new()
        };
        let search = |engine, reason| Search { engine, reason };
        meter.start(search("Cranelift JIT", None));
        meter.record(bfs(1, 2000));
        meter.record(bfs(2, 5000));
        assert!(matches!(
            meter.latest,
            Some(Snapshot::Bfs {
                init: Some(1234),
                init_generated: Some(2000),
                ..
            })
        ));
        meter.start(search("Cranelift JIT", None));
        let walking = Snapshot::Simulate {
            generated: 11,
            traces: 2,
            init: Some(3),
        };
        meter.record(walking);
        assert_eq!((meter.latest, meter.init), (Some(walking), None));
        let why = "the encoding overflowed".to_owned();
        meter.start(search("interpreter", Some(why)));
        assert_eq!((meter.attempt, meter.latest, meter.init), (3, None, None));
        assert_eq!(
            meter.search.unwrap().restarted(),
            "Search restarted on the interpreter because the encoding overflowed. Counts start again at Init."
        );
    }

    #[test]
    fn polling_respects_short_intervals_and_earlier_deadlines() {
        let default = Cadence {
            first: Duration::from_secs(2),
            every: Duration::from_secs(10),
        };
        assert_eq!(default.wait(None), Duration::from_millis(100));
        let short = Cadence::with_override(default, Some("0.005"));
        assert_eq!(short.wait(None), Duration::from_millis(5));
        assert_eq!(short.wait(Some(default.every)), Duration::from_millis(5));
        let sooner = Duration::from_millis(2);
        assert_eq!(short.wait(Some(sooner)), sooner);
        assert!(!short.wait(Some(Duration::ZERO)).is_zero());
        for ignored in [None, Some("nope"), Some("0"), Some("-1"), Some("1e300")] {
            assert_eq!(Cadence::with_override(default, ignored), default);
        }
    }

    #[test]
    fn the_interval_variable_overrides_both_delays() {
        let default = Cadence {
            first: Duration::from_secs(3),
            every: Duration::from_secs(60),
        };
        for ignored in [None, Some("nope"), Some("0")] {
            assert_eq!(Cadence::with_override(default, ignored), default);
        }
        let half = Duration::from_millis(500);
        assert_eq!(
            Cadence::with_override(default, Some("0.5")),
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
            previous: (1000, 0),
        };
        assert_eq!(
            human_line(&bfs(7, 5000), &tick),
            "progress: depth 7, 5,000 states generated, 1,234 distinct, 56 on queue (2.0K states/s, 1:15)"
        );
        assert_eq!(grouped(999), "999");
        assert_eq!(grouped(11_513_569), "11,513,569");
    }
}
