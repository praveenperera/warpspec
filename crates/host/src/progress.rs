//! Live progress of a long search, for `warpspec check` and `warpspec tlc` to show while the
//! runner works
//!
//! With `WARPSPEC_PROGRESS` set, the drivers publish what they have counted at each level
//! boundary (and a simulation after each block of behaviors), and a background thread writes
//! the latest counts to stderr, at most every [`TICK`], as one line starting with [`PREFIX`]
//! and holding a JSON object. `warpspec` reads those lines off the runner's stderr and keeps
//! them out of the rest of it. A process that runs the drivers in itself sets a [`set_hook`]
//! instead, which takes each count as it is published, and no line is written. While a
//! counterexample is built the drivers [`pause`], which a line or the hook passes on at once,
//! so no report shows the stopped search's counts as if it still ran. The search itself only
//! stores a few numbers under a lock once a level, so a run without the variable, or with it,
//! pays nothing measurable

use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Duration;

use serde_json::{Value, json};

/// The variable that turns progress lines on
pub const ENV: &str = "WARPSPEC_PROGRESS";
/// What starts a progress line on stderr; the rest of the line is a JSON object
pub const PREFIX: &str = "warpspec-progress ";
/// How often the background thread writes the latest counts, when they changed
const TICK: Duration = Duration::from_millis(250);

/// What a search has counted so far
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Snapshot {
    /// A breadth-first search at the start of expanding level `depth`, or where it stopped in
    /// it (`stopped`), with `init` distinct initial states and `init_generated` generated
    /// initial states once level 1 starts
    Bfs { depth: u64, generated: u64, distinct: u64, queue: u64, init: Option<u64>, init_generated: Option<u64> },
    /// A depth-first search with `init` distinct initial states, iterating to behaviors of
    /// `depth` states
    Dfid { depth: u64, generated: u64, distinct: u64, init: u64 },
    /// A simulation, after `traces` behaviors from the `init` initial states it generated
    Simulate { generated: u64, traces: u64, init: Option<u64> },
}

impl Snapshot {
    /// The counts of a simulation whose counts were `before`, after `traces` more behaviors that
    /// generated `generated` states
    fn walked(before: Option<Self>, generated: u64, traces: u64) -> Self {
        let (g, t, init) = match before {
            Some(Snapshot::Simulate { generated, traces, init }) => (generated, traces, init),
            Some(Snapshot::Bfs { .. } | Snapshot::Dfid { .. }) | None => (0, 0, None),
        };
        Snapshot::Simulate { generated: g + generated, traces: t + traces, init }
    }

    fn to_json(self) -> Value {
        match self {
            Snapshot::Bfs { depth, generated, distinct, queue, init, init_generated } => {
                json!({"kind": "bfs", "depth": depth, "generated": generated, "distinct": distinct, "queue": queue, "init": init, "init_generated": init_generated})
            }
            Snapshot::Dfid { depth, generated, distinct, init } => {
                json!({"kind": "dfid", "depth": depth, "generated": generated, "distinct": distinct, "init": init})
            }
            Snapshot::Simulate { generated, traces, init } => {
                json!({"kind": "simulate", "generated": generated, "traces": traces, "init": init})
            }
        }
    }
}

/// What the drivers tell a process reporting their progress
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The latest counts of a running search
    Count(Snapshot),
    /// The search stands still while its counterexample is built, until the next count
    Paused,
}

impl Event {
    /// The event a progress line of a runner's stderr holds: none for any other line, and an
    /// inner none for one this version does not read
    pub fn parse(line: &str) -> Option<Option<Self>> {
        let v: Value = match serde_json::from_str(line.strip_prefix(PREFIX)?.trim_end()) {
            Ok(v) => v,
            Err(_) => return Some(None),
        };
        let n = |key: &str| v[key].as_u64();
        Some((|| {
            Some(Event::Count(match v["kind"].as_str()? {
                "paused" => return Some(Event::Paused),
                "bfs" => Snapshot::Bfs {
                    depth: n("depth")?,
                    generated: n("generated")?,
                    distinct: n("distinct")?,
                    queue: n("queue")?,
                    init: n("init"),
                    init_generated: n("init_generated"),
                },
                "dfid" => Snapshot::Dfid { depth: n("depth")?, generated: n("generated")?, distinct: n("distinct")?, init: n("init")? },
                "simulate" => Snapshot::Simulate { generated: n("generated")?, traces: n("traces")?, init: n("init") },
                _ => return None,
            }))
        })())
    }
}

/// The latest counts, and whether the thread has written them
struct Latest {
    snapshot: Option<Snapshot>,
    dirty: bool,
    /// Distinct initial states, once level 1 started
    init: Option<u64>,
    /// Generated initial states (including pruned/duplicate ones), once level 1 started
    init_generated: Option<u64>,
    /// The counts of the level a breadth-first search last started, which `stopped` may
    /// replace in `snapshot` with where the search stopped in it
    started: Option<Snapshot>,
    /// Whether `snapshot` is TLC's totals where the search stopped, which `stopped` placed in
    /// the level, rather than counts the level started from or a search's running counts
    placed: bool,
}

static LATEST: Mutex<Latest> = Mutex::new(Latest { snapshot: None, dirty: false, init: None, init_generated: None, started: None, placed: false });

/// What takes the events in place of progress lines, while it is set
static HOOK: Mutex<Option<fn(Event)>> = Mutex::new(None);

/// Held while a progress line is written, so a pause is never written before a count that
/// came ahead of it
static WRITE: Mutex<()> = Mutex::new(());

/// Hands each event the drivers publish to `hook`, on the publishing thread, in place of
/// progress lines, until a later call sets another or `None`. The hook must not block: it
/// runs where a level starts
pub fn set_hook(hook: Option<fn(Event)>) {
    *HOOK.lock().unwrap_or_else(PoisonError::into_inner) = hook;
}

/// Runs `f`, a search run again to settle what an earlier one found, without publishing its
/// counts: no progress line or hook sees them, and the earlier search's stay the latest
pub fn quiet<T>(f: impl FnOnce() -> T) -> T {
    fn ignore(_: Event) {}
    let hook = HOOK.lock().unwrap_or_else(PoisonError::into_inner).replace(ignore as fn(Event));
    let earlier = {
        let l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        (l.snapshot, l.init, l.placed)
    };
    let out = f();
    *HOOK.lock().unwrap_or_else(PoisonError::into_inner) = hook;
    let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
    (l.snapshot, l.init, l.placed, l.dirty) = (earlier.0, earlier.1, earlier.2, false);
    out
}

/// Forgets the counts of an earlier search, for a process that runs the drivers more than once
pub fn reset() {
    *LATEST.lock().unwrap_or_else(PoisonError::into_inner) = Latest { snapshot: None, dirty: false, init: None, init_generated: None, started: None, placed: false };
}

fn hook() -> Option<fn(Event)> {
    *HOOK.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Whether this process writes progress lines; the first call starts the writer thread
fn enabled() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| {
        let on = std::env::var_os(ENV).is_some_and(|v| !v.is_empty() && v != "0");
        if on {
            let started = std::thread::Builder::new().name("progress".into()).spawn(|| {
                loop {
                    std::thread::sleep(TICK);
                    write_latest();
                }
            });
            return started.is_ok();
        }
        on
    })
}

fn write_latest() {
    let _writing = WRITE.lock().unwrap_or_else(PoisonError::into_inner);
    let snapshot = {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        if !l.dirty {
            return;
        }
        l.dirty = false;
        l.snapshot
    };
    if let Some(s) = snapshot {
        eprintln!("{PREFIX}{}", s.to_json());
    }
}

/// Notes that the search stands still while its counterexample is built, which can take
/// longer than a small search did when the code that traces it compiles first: a report would
/// show the stopped search's counts as if it still ran. The next count ends the pause, as a
/// search that goes on after a trace, such as `--continue`'s, publishes one
pub fn pause() {
    if let Some(h) = hook() {
        LATEST.lock().unwrap_or_else(PoisonError::into_inner).dirty = false;
        h(Event::Paused);
        return;
    }
    if !enabled() {
        return;
    }
    let _writing = WRITE.lock().unwrap_or_else(PoisonError::into_inner);
    // a count published before the pause goes unwritten rather than after it
    LATEST.lock().unwrap_or_else(PoisonError::into_inner).dirty = false;
    eprintln!("{PREFIX}{}", json!({"kind": "paused"}));
}

/// Records `snapshot` as the search's latest counts. TLC reports every level a depth-first
/// search starts, so its line is written at once
pub fn publish(snapshot: Snapshot) {
    if let Some(h) = hook() {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        l.snapshot = Some(snapshot);
        l.placed = false;
        drop(l);
        h(Event::Count(snapshot));
        return;
    }
    if !enabled() {
        return;
    }
    let starts = {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        let starts = match (snapshot, l.snapshot) {
            (Snapshot::Dfid { depth, .. }, Some(Snapshot::Dfid { depth: last, .. })) => depth != last,
            (Snapshot::Dfid { .. }, _) => true,
            (Snapshot::Bfs { .. } | Snapshot::Simulate { .. }, _) => false,
        };
        l.snapshot = Some(snapshot);
        l.placed = false;
        l.dirty = true;
        starts
    };
    if starts {
        write_latest();
    }
}

/// Records a breadth-first search starting level `depth` with `queue` states to expand
///
/// The counts are kept with or without progress lines, since a search that stops on a
/// violation reports them as where it stopped (see [`last_level`])
pub fn level(depth: u64, generated: u64, distinct: u64, queue: u64) {
    let hook = hook();
    let on = hook.is_none() && enabled();
    let snapshot = {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        // as level 1 starts, every distinct and generated state is from Init
        if depth == 1 {
            l.init = Some(distinct);
            l.init_generated = Some(generated);
        }
        let s = Snapshot::Bfs { depth, generated, distinct, queue, init: l.init, init_generated: l.init_generated };
        l.snapshot = Some(s);
        l.started = Some(s);
        l.placed = false;
        l.dirty = on;
        s
    };
    if let Some(h) = hook {
        h(Event::Count(snapshot));
    }
}

/// Where a breadth-first search stopped partway through a level, with TLC's totals there
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stop {
    /// The level's depth, generated and distinct counts as `level` took them
    pub start: (u64, u64, u64),
    /// The depth of the state graph searched: the level's, or the next one's once the level
    /// found a new state, the failing one included
    pub depth: u64,
    /// States generated, up to and including the failing one
    pub generated: u64,
    /// Distinct states found, a new failing state included, as TLC adds a state before it
    /// checks it
    pub distinct: u64,
    /// States left on the queue: the level's after the failing one's source, and the new
    /// states found before the failing one
    pub queue: u64,
}

/// Records where a breadth-first search stopped partway through the level it last started,
/// or with `at` None the level's counts again; when `at` is about another level than the
/// search's last, the counts stay
pub fn stopped(at: Option<Stop>) {
    let hook = hook();
    let on = hook.is_none() && enabled();
    let snapshot = {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(level @ Snapshot::Bfs { depth: d, generated: g, distinct: x, init, init_generated, .. }) = l.started else { return };
        let (s, placed) = match at {
            Some(at) if at.start != (d, g, x) => return,
            Some(Stop { depth, generated, distinct, queue, .. }) => (Snapshot::Bfs { depth, generated, distinct, queue, init, init_generated }, true),
            None => (level, false),
        };
        l.snapshot = Some(s);
        l.placed = placed;
        l.dirty = on;
        s
    };
    if let Some(h) = hook {
        h(Event::Count(snapshot));
    }
}

/// Records a breadth-first search that stopped while it computed the initial states, having
/// generated `generated` of them and found `distinct`, each queued as TLC queues it: TLC's
/// totals there, at depth 1, where TLC reports no total of Init
pub fn stopped_in_init(generated: u64, distinct: u64) {
    let hook = hook();
    let on = hook.is_none() && enabled();
    let snapshot = Snapshot::Bfs { depth: 1, generated, distinct, queue: distinct, init: None, init_generated: None };
    {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        l.snapshot = Some(snapshot);
        l.placed = true;
        l.dirty = on;
    }
    if let Some(h) = hook {
        h(Event::Count(snapshot));
    }
}

/// Whether [`last_level`] is TLC's totals where the search stopped, which [`stopped`] or
/// [`stopped_in_init`] placed, rather than the counts the failing level started from
pub fn stop_placed() -> bool {
    LATEST.lock().unwrap_or_else(PoisonError::into_inner).placed
}

/// The counts of the last level a breadth-first search started, as JSON: what TLC reports as
/// its totals when the search stops on a violation or an error
pub fn last_level() -> Option<Value> {
    match LATEST.lock().unwrap_or_else(PoisonError::into_inner).snapshot {
        Some(Snapshot::Bfs { depth, generated, distinct, queue, init, init_generated }) => {
            Some(json!({"depth": depth, "generated": generated, "distinct": distinct, "queue": queue, "init": init, "init_generated": init_generated}))
        }
        _ => None,
    }
}

/// Records a simulation that generated its `init` initial states and starts to walk from them
pub fn walks_start(init: u64) {
    publish(Snapshot::Simulate { generated: init, traces: 0, init: Some(init) });
}

/// Adds a block of simulated behaviors to the simulation's counts
pub fn simulated(generated: u64, traces: u64) {
    let hook = hook();
    if hook.is_none() && !enabled() {
        return;
    }
    let snapshot = {
        let mut l = LATEST.lock().unwrap_or_else(PoisonError::into_inner);
        let s = Snapshot::walked(l.snapshot, generated, traces);
        l.snapshot = Some(s);
        l.placed = false;
        l.dirty = hook.is_none();
        s
    };
    if let Some(h) = hook {
        h(Event::Count(snapshot));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lines_carry_each_kind_of_count() {
        let bfs = Snapshot::Bfs { depth: 3, generated: 10, distinct: 7, queue: 2, init: Some(1), init_generated: Some(2) }.to_json();
        assert_eq!(bfs, json!({"kind": "bfs", "depth": 3, "generated": 10, "distinct": 7, "queue": 2, "init": 1, "init_generated": 2}));
        let sim = Snapshot::Simulate { generated: 5, traces: 1, init: Some(2) }.to_json();
        assert_eq!(sim, json!({"kind": "simulate", "generated": 5, "traces": 1, "init": 2}));
        let dfid = Snapshot::Dfid { depth: 4, generated: 9, distinct: 6, init: 2 }.to_json();
        assert_eq!(dfid, json!({"kind": "dfid", "depth": 4, "generated": 9, "distinct": 6, "init": 2}));
    }

    #[test]
    fn a_simulations_later_counts_keep_its_initial_states() {
        let started = Snapshot::Simulate { generated: 3, traces: 0, init: Some(3) };
        let first = Snapshot::walked(Some(started), 8, 2);
        assert_eq!(first, Snapshot::Simulate { generated: 11, traces: 2, init: Some(3) });
        let next = Snapshot::walked(Some(first), 4, 1);
        assert_eq!(next, Snapshot::Simulate { generated: 15, traces: 3, init: Some(3) });
        let bfs = Snapshot::Bfs { depth: 3, generated: 10, distinct: 7, queue: 2, init: Some(1), init_generated: Some(2) };
        assert_eq!(Snapshot::walked(Some(bfs), 4, 1), Snapshot::Simulate { generated: 4, traces: 1, init: None });
    }

    #[test]
    fn a_line_reads_back_as_the_event_it_was_written_for() {
        for s in [
            Snapshot::Bfs { depth: 3, generated: 10, distinct: 7, queue: 2, init: Some(1), init_generated: None },
            Snapshot::Dfid { depth: 4, generated: 9, distinct: 6, init: 2 },
            Snapshot::Simulate { generated: 5, traces: 1, init: Some(2) },
            Snapshot::Simulate { generated: 5, traces: 1, init: None },
        ] {
            assert_eq!(Event::parse(&format!("{PREFIX}{}\n", s.to_json())), Some(Some(Event::Count(s))));
        }
        assert_eq!(Event::parse(&format!("{PREFIX}{}", json!({"kind": "paused"}))), Some(Some(Event::Paused)));
        assert_eq!(Event::parse("checker error: table full"), None);
        for damaged in ["not json", "{\"kind\":\"bfs\",\"depth\":1}", "{\"kind\":\"walk\"}"] {
            assert_eq!(Event::parse(&format!("{PREFIX}{damaged}")), Some(None));
        }
    }
}
