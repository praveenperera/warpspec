//! What TLC does once its search ends, as one typed schedule: how the search ended
//! ([`SearchEnd`]), the trace TLC's printer shows ([`Display`], ending in [`DisplayEnd`]), the
//! worker's own walk of the counterexample and the ALIAS over it ([`Witness`], ending in
//! [`WitnessEnd`]), and the POSTCONDITIONs ([`Postconditions`])
//!
//! Each step is a consuming transition on a value whose fields are private, so an engine runs
//! TLC's operations only in TLC's order: it recovers and shows the states its cursor asks for,
//! a row reaches the printed trace only once the engine showed it, and only
//! [`WitnessEnd::Ready`] carries the [`Counterexample`] a POSTCONDITION reads. Schedule
//! states are invariant in their lifetime parameter `'r`, tying transitions that share a run's
//! lifetime together
//!
//! The order is TLC's own (`TLCTrace.printTrace`, `ConcurrentTLCTrace.getTrace`,
//! `Worker.doPostCondition`, `ModelChecker.doInit`, `LiveWorker.printTrace`, `Tool.evalAlias`):
//!
//! 1. The printer recovers every state before the expanded state `s1` by fingerprint, then
//!    shows each, paired with the next and the last with `s1`, each reading the trace up to
//!    itself as `Trace`
//! 2. It recovers `s1` by fingerprint and shows it paired with the successor `s2`, or with
//!    itself where `s1` has none
//! 3. It rebuilds `s2` from `s1` by equality and shows it paired with itself
//! 4. Where `s1` is initial nothing is recovered: `s1` is shown before `s2` is rebuilt, both
//!    reading `<<>>` as `Trace`, and an initial `s1` with no successor is printed raw
//! 5. A recovery error ends the printing: an evaluation error interrupts it and the worker's
//!    walk still follows, a missing transition exits TLC
//! 6. The worker recovers the counterexample again on its own, then evaluates the ALIAS on
//!    each of its states with no `Trace` binding, paired with the next and the last with
//!    itself, even with no POSTCONDITION
//! 7. The POSTCONDITIONs are all resolved before any is evaluated, then the `_POSSIBLE`
//!    checks and the POSTCONDITIONs are evaluated in that order up to the first that does
//!    not hold

// a new variant of a schedule enum must choose its arm in every match here
#![deny(clippy::wildcard_enum_match_arm)]

use core::marker::PhantomData;
use core::num::NonZeroU32;

use crate::RaisedKind;
use crate::check_order::CheckMode;
use crate::trace_recovery::{CounterexampleRecovery, RecoveryFailureKind, TlcRecoveryEffect};

/// Invariant lifetime marker tying states of a single schedule together
type Brand<'r> = PhantomData<fn(&'r ()) -> &'r ()>;

/// Where the rows of a printed trace or the values of a counterexample are kept. Only this
/// schedule pushes into it, once the engine showed or evaluated what it pushes
pub trait RowSink {
    type Row;
    /// Keeps `row` after those kept before it
    fn push(&mut self, row: Self::Row);
}

// ------------------------------------------------------------------------------------------
// totals

/// TLC's totals once its search is done, as `TLCGet` reads them in a POSTCONDITION and TLC
/// reports them. Only [`Totals::of_stop`] makes them, from counts taken at TLC's own stop
/// point ([`StopCounts::AtStop`]) where no schedule decides them
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExactTotals {
    generated: u64,
    distinct: u64,
    queue: u64,
    diameter: u64,
    initial: u64,
    duration: u64,
}

/// What a search counted: the states generated, the distinct states found, the states left
/// on the queue, TLC's reporting diameter ([`reporting_diameter`]), the initial states
/// generated (`TLCGet("stats").initial`), and the elapsed search seconds. Where they were
/// counted is [`StopCounts`]'s to say
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SearchCounts {
    pub generated: u64,
    pub distinct: u64,
    pub queue: u64,
    pub diameter: u64,
    pub initial: u64,
    pub duration: u64,
}

/// Only model replay can promote a runner snapshot to finalizer input
///
/// Where an engine took a stopped search's counts, which it states where it counts them, so
/// counts taken anywhere but TLC's own stop point never pose as TLC's totals
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StopCounts {
    /// Counted state by state up to the point TLC stops, as TLC counts them
    AtStop(SearchCounts),
    /// Counted at the start of the level the search stopped in, as a level-synchronous (GPU)
    /// search counts: what it had done before that level, a diagnostic and never TLC's totals
    LevelStart(SearchCounts),
    /// Not counted as TLC counts
    NotCounted,
}

/// A level-synchronous search's counts at the start of the level it stopped in: a diagnostic
/// of the work before that level, which no `TLCGet` and no report of TLC's totals reads
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LevelStartCounts(SearchCounts);

impl LevelStartCounts {
    /// The counts, for a diagnostic only
    pub const fn diagnostic(&self) -> &SearchCounts {
        &self.0
    }
}

/// One of TLC's totals, as `TLCGet` names it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stat {
    /// `TLCGet("generated")`
    Generated,
    /// `TLCGet("distinct")`
    Distinct,
    /// `TLCGet("queue")`
    Queue,
    /// `TLCGet("diameter")`
    Diameter,
    /// `TLCGet("stats").initial`, which no direct key reads
    Initial,
    /// `TLCGet("duration")`
    Duration,
}

impl Stat {
    /// The total a direct `TLCGet(key)` reads, none for a key that names no direct counter
    pub fn of_key(key: &str) -> Option<Stat> {
        match key {
            "generated" => Some(Stat::Generated),
            "distinct" => Some(Stat::Distinct),
            "queue" => Some(Stat::Queue),
            "diameter" => Some(Stat::Diameter),
            "duration" => Some(Stat::Duration),
            _ => None,
        }
    }
}

impl ExactTotals {
    /// The total `stat`
    pub const fn get(&self, stat: Stat) -> u64 {
        match stat {
            Stat::Generated => self.generated,
            Stat::Distinct => self.distinct,
            Stat::Queue => self.queue,
            Stat::Diameter => self.diameter,
            Stat::Initial => self.initial,
            Stat::Duration => self.duration,
        }
    }

    /// The states generated
    pub const fn generated(&self) -> u64 {
        self.get(Stat::Generated)
    }

    /// The distinct states found
    pub const fn distinct(&self) -> u64 {
        self.get(Stat::Distinct)
    }

    /// The states left on the queue
    pub const fn queue(&self) -> u64 {
        self.get(Stat::Queue)
    }

    /// `TLCGet("diameter")` and `TLCGet("stats").diameter`
    pub const fn diameter(&self) -> u64 {
        self.get(Stat::Diameter)
    }

    /// `TLCGet("stats").initial`: initial states generated (including duplicates and pruned states)
    pub const fn initial(&self) -> u64 {
        self.get(Stat::Initial)
    }

    /// `TLCGet("duration")` and `TLCGet("stats").duration`: whole seconds elapsed
    pub const fn duration(&self) -> u64 {
        self.get(Stat::Duration)
    }
}

/// Narrows an unsigned `TLCGet("stats")` counter to TLC's signed 32-bit integer value
/// (`IntValue.narrowToIntValue`), returning `-1` when `n` exceeds `i32::MAX`
pub const fn narrow_stat_u64(n: u64) -> i64 {
    if n <= i32::MAX as u64 { n as i64 } else { -1 }
}

/// Why a search has no totals TLC would read
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TotalsUnavailable {
    /// Several workers stopped at a failure, where TLC's counts depend on its schedule
    ParallelStop,
    /// The engine did not count the search as TLC does
    NotCounted,
    /// The engine counted only to the start of the level it stopped in
    LevelStart,
}

/// A search's totals: TLC's, a level-synchronous search's diagnostic counts, or why there are
/// none to read
///
/// Exact totals come only from [`Totals::of_stop`], which knows where TLC's counts depend
/// on its schedule and where they were taken:
///
/// ```compile_fail
/// use warpspec_abi::finalization::{ExactTotals, Totals};
/// let _ = Totals::Exact(ExactTotals {
///     generated: 1,
///     distinct: 1,
///     queue: 0,
///     diameter: 1,
///     initial: 1,
///     duration: 0,
/// });
/// ```
///
/// Counts from the start of a level never read as TLC's, whatever the schedule:
///
/// ```
/// use core::num::NonZeroU32;
/// use warpspec_abi::finalization::{
///     Executor, MainEnd, SearchCounts, Stat, StopCounts, Totals, TotalsUnavailable,
/// };
/// let counts = SearchCounts {
///     generated: 2,
///     distinct: 1,
///     queue: 0,
///     diameter: 1,
///     initial: 1,
///     duration: 0,
/// };
/// let one = NonZeroU32::new(1).unwrap();
/// let exact = Totals::of_stop(one, Executor::Worker, StopCounts::AtStop(counts));
/// assert_eq!(exact.stat(Stat::Generated), Ok(2));
/// let level = Totals::of_stop(one, Executor::Worker, StopCounts::LevelStart(counts));
/// assert_eq!(level.exact().err(), Some(TotalsUnavailable::LevelStart));
/// assert_eq!(level.stat(Stat::Generated), Err(TotalsUnavailable::LevelStart));
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Totals {
    /// TLC's own totals, taken at its stop point
    Exact(ExactTotals),
    /// Counts taken at the start of the level the search stopped in, short of TLC's totals
    LevelStart(LevelStartCounts),
    /// No totals a finalizer may read, and why
    Unavailable(TotalsUnavailable),
}

impl Totals {
    /// The totals TLC's finalizers read once the search stopped where `executor` runs them,
    /// with `tlc_workers` of TLC's workers: the search's `counts`, where they were taken at
    /// TLC's stop point and are TLC's. With several workers, a failure a worker met, or a
    /// lasso a liveness check found while they ran, stops them at counts their schedule
    /// decides; Init and a finished search are counted alike on any schedule
    pub fn of_stop(tlc_workers: NonZeroU32, executor: Executor, counts: StopCounts) -> Totals {
        let counts = match counts {
            StopCounts::AtStop(c) => c,
            StopCounts::LevelStart(c) => return Totals::LevelStart(LevelStartCounts(c)),
            StopCounts::NotCounted => return Totals::Unavailable(TotalsUnavailable::NotCounted),
        };
        let determinate = match executor {
            Executor::Main(MainEnd::Finished | MainEnd::InitialFailure | MainEnd::Simulated) => {
                true
            }
            Executor::Worker | Executor::Liveness => tlc_workers.get() == 1,
        };
        match determinate {
            true => Totals::Exact(ExactTotals {
                generated: counts.generated,
                distinct: counts.distinct,
                queue: counts.queue,
                diameter: counts.diameter,
                initial: counts.initial,
                duration: counts.duration,
            }),
            false => Totals::Unavailable(TotalsUnavailable::ParallelStop),
        }
    }

    /// The whole record of TLC's totals, `Err` with why where a read of them must be
    /// refused. The one projection every read goes through, a single field's included
    /// ([`Self::stat`])
    pub const fn exact(&self) -> Result<&ExactTotals, TotalsUnavailable> {
        match self {
            Totals::Exact(t) => Ok(t),
            Totals::LevelStart(_) => Err(TotalsUnavailable::LevelStart),
            Totals::Unavailable(why) => Err(*why),
        }
    }

    /// One of TLC's totals, through [`Self::exact`]
    pub const fn stat(&self, stat: Stat) -> Result<u64, TotalsUnavailable> {
        match self.exact() {
            Ok(t) => Ok(t.get(stat)),
            Err(why) => Err(why),
        }
    }
}

/// TLC's reporting diameter (`TLCTrace.getLevelForReporting`): the level of the last state the
/// search wrote, never below 1, so a search with no initial state reports 1 while its depth is
/// 0. `deepest_written` is the level of the deepest state the search kept, counting initial
/// states as level 1
pub const fn reporting_diameter(deepest_written: u64) -> u64 {
    if deepest_written > 1 {
        deepest_written
    } else {
        1
    }
}

// ------------------------------------------------------------------------------------------
// how a search ends

/// How a check ended, as far as TLC's post-search finalizers (`ALIAS` witness, the cfg's
/// POSTCONDITIONs and `_POSSIBLE` predicates, `-dumpTrace`) are concerned
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckEnd {
    /// The search finished, or stopped at a violated invariant or safety property, or at a
    /// deadlock
    Answered,
    /// Init left a variable unassigned
    InitIncomplete,
    /// Evaluation raised an error TLC raises too
    Raised {
        /// TLC raised it computing a successor before Next generated it, so a state that
        /// generated none before it is one TLC checks for a deadlock too
        before_deadlock: bool,
        /// The state whose expansion raised generated no successor, with deadlock checking
        then_deadlocked: bool,
    },
    /// A temporal property's lasso
    LivenessViolated,
    /// The check ended with no answer TLC finalizes: a failed postcondition, an encoding
    /// limit, a stop, a build or a pause
    Unanswered,
}

impl CheckEnd {
    /// Whether the worker whose finalizers run on this end is the one that reported the
    /// failure, which TLC's `CounterExample` records as no `console` field: a worker whose
    /// expansion raised runs them from its deadlock check, after the error stopped the
    /// search (`ModelChecker.done`), so its counterexample has `console |-> FALSE`. The
    /// simulator runs them itself, once its workers have stopped, and never records the field
    pub const fn counterexample_on_console(self, mode: CheckMode) -> bool {
        match self {
            CheckEnd::Raised { .. } => mode.simulates(),
            CheckEnd::Answered
            | CheckEnd::InitIncomplete
            | CheckEnd::LivenessViolated
            | CheckEnd::Unanswered => true,
        }
    }
}

/// Whether TLC runs its post-search finalizers once a check in `mode` ends with `end`.
/// `-continue` reads this for the failure it stops at, as it would without `-continue`.
///
/// The simulator (`Simulator.simulate`) runs them after its first behavior starts however the
/// behaviors end, a raised error included, with that error's trace as the counterexample.
/// An error on an initial state returns before any behavior starts, so a caller asks only of a
/// simulation that got past them
pub fn finalizers_follow(mode: CheckMode, end: CheckEnd) -> bool {
    let exhaustive = match mode {
        CheckMode::Bfs | CheckMode::Continue => true,
        CheckMode::Dfid | CheckMode::Simulate | CheckMode::Generate => false,
        // warpspec's own trace conformance has no TLC finalizers to match
        CheckMode::Conform => return false,
    };
    match end {
        CheckEnd::Answered => true,
        // TLC's `doPostCondition` runs after an incomplete initial state too
        CheckEnd::InitIncomplete => exhaustive,
        // `Worker.run` checks a state whose expansion raised before Next generated any
        // successor for a deadlock, and its `doPostCondition` runs them even though the
        // search already stopped on the error
        CheckEnd::Raised {
            before_deadlock,
            then_deadlocked,
        } => mode.simulates() || exhaustive && before_deadlock && then_deadlocked,
        // the simulator checks them after each behavior's liveness, and the breadth-first
        // search once its liveness check fails; TLC's depth-first one is not known to
        CheckEnd::LivenessViolated => exhaustive || mode.simulates(),
        CheckEnd::Unanswered => false,
    }
}

/// What follows the expanded state `s1` of a finite trace TLC prints
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FiniteEnd {
    /// The successor `s2`, the trace's last state, which the search kept or had seen
    Stored,
    /// The successor `s2`, which a CONSTRAINT or ACTION_CONSTRAINT pruned
    Pruned,
    /// No successor: `s1` deadlocked, or its expansion raised before giving one
    Expanded,
}

/// The shape of a finite trace TLC prints: its number of states and its end
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FiniteTrace {
    states: usize,
    end: FiniteEnd,
}

impl FiniteTrace {
    /// A trace of `states` states ending at `end`, none where the states cannot hold that end
    pub const fn new(states: usize, end: FiniteEnd) -> Option<Self> {
        let least = match end {
            FiniteEnd::Stored | FiniteEnd::Pruned => 2,
            FiniteEnd::Expanded => 1,
        };
        if states < least {
            return None;
        }
        Some(FiniteTrace { states, end })
    }

    /// The number of states
    pub const fn states(&self) -> usize {
        self.states
    }

    /// What follows the expanded state
    pub const fn end(&self) -> FiniteEnd {
        self.end
    }

    /// The index of the expanded state `s1`
    pub const fn expanded(&self) -> usize {
        match self.end {
            FiniteEnd::Stored | FiniteEnd::Pruned => self.states - 2,
            FiniteEnd::Expanded => self.states - 1,
        }
    }

    /// The index of the successor `s2`, if any
    pub const fn successor(&self) -> Option<usize> {
        match self.end {
            FiniteEnd::Stored | FiniteEnd::Pruned => Some(self.states - 1),
            FiniteEnd::Expanded => None,
        }
    }
}

/// Whether TLC's worker walks the counterexample again once the printer returns, and how
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WitnessPlan {
    /// The worker walks it and its observers read it: an ALIAS, a POSTCONDITION or an
    /// effect of the walk. `postconditions` says whether TLC evaluates the cfg's
    /// POSTCONDITIONs after it ([`finalizers_follow`])
    Walk {
        walk: CounterexampleRecovery,
        alias: bool,
        postconditions: bool,
    },
    /// The worker builds no counterexample, or nothing observes it
    None,
}

/// Whether TLC's worker builds a counterexample once its printer returns
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Builds {
    /// `Worker.doNextSetErr` and `doPostCondition` build one after a worker's failure
    Counterexample,
    /// A diagnostic trace has none
    Nothing,
}

/// A failure TLC's printer shows as a finite trace, then hands to the worker's walk
pub struct WorkerFailure<'r> {
    trace: FiniteTrace,
    brand: Brand<'r>,
}

/// A failure on an initial state (`ModelChecker.doInit`), whose counterexample is the raw
/// state
pub struct InitialFailure<'r> {
    alias: bool,
    postconditions: bool,
    brand: Brand<'r>,
}

/// A temporal property's lasso (`LiveWorker.printTrace`), or the finite trace to a state
/// that violates a safety part of one, which TLC's liveness checker prints the same way
pub struct Lasso<'r> {
    stem: usize,
    states: usize,
    close: LassoClose,
    shape: LivenessTrace,
    postconditions: bool,
    brand: Brand<'r>,
}

/// What TLC's liveness checker prints
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LivenessTrace {
    /// A behavior that ends in a cycle
    Lasso,
    /// A finite behavior whose last state violates a safety part of a temporal property
    SafetyPrefix,
}

/// How a lasso's last state steps on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LassoClose {
    /// Back to the state at this index, where the cycle begins
    BackTo(usize),
    /// It stutters
    Stutter,
}

/// An error TLC prints with a trace whose worker builds no counterexample to finalize
pub struct DiagnosticEnd<'r> {
    trace: FiniteTrace,
    brand: Brand<'r>,
}

/// How a search ended, as TLC's schedule after it reads it
pub enum SearchEnd<'r> {
    /// The search finished, or a TLC operator stopped it with no failure
    Success(Totals),
    Initial(InitialFailure<'r>),
    Worker(WorkerFailure<'r>),
    Liveness(Lasso<'r>),
    Diagnostic(DiagnosticEnd<'r>),
    /// The search stopped with no answer TLC finalizes
    Stopped(Stop),
}

/// Why a search stopped with nothing to finalize
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stop {
    /// It continued past its failures (`-continue`)
    Continued,
    /// Its end is one TLC runs no finalizer after
    Unanswered,
}

impl<'r> WorkerFailure<'r> {
    /// A failure shown as `trace`, after which the worker walks the counterexample as the
    /// printer's outcome decides ([`DisplayEnd::into_witness`])
    pub const fn new(trace: FiniteTrace) -> Self {
        WorkerFailure {
            trace,
            brand: PhantomData,
        }
    }

    /// The trace TLC prints
    pub const fn trace(&self) -> FiniteTrace {
        self.trace
    }

    /// TLC's printer over the trace, keeping the rows it shows in `rows`
    pub fn display<B: RowSink>(self, rows: B) -> Display<'r, B> {
        Display::start(self.trace, Builds::Counterexample, rows)
    }
}

impl<'r> DiagnosticEnd<'r> {
    /// An error shown as `trace`, with no counterexample after it
    pub const fn new(trace: FiniteTrace) -> Self {
        DiagnosticEnd {
            trace,
            brand: PhantomData,
        }
    }

    /// TLC's printer over the trace, keeping the rows it shows in `rows`
    pub fn display<B: RowSink>(self, rows: B) -> Display<'r, B> {
        Display::start(self.trace, Builds::Nothing, rows)
    }
}

impl<'r> InitialFailure<'r> {
    /// A failure on an initial state, shown under the ALIAS where `alias`, after which the
    /// POSTCONDITIONs follow where `postconditions`
    pub const fn new(alias: bool, postconditions: bool) -> Self {
        InitialFailure {
            alias,
            postconditions,
            brand: PhantomData,
        }
    }

    /// The state as TLC prints it: under the ALIAS, paired with itself and reading `<<s>>`
    /// as `Trace`, or raw. Its counterexample is the raw state
    pub fn show(self) -> InitialShow<'r> {
        InitialShow {
            alias: self.alias,
            postconditions: self.postconditions,
            brand: PhantomData,
        }
    }
}

/// The one row an initial failure prints, before the engine showed it
pub struct InitialShow<'r> {
    alias: bool,
    postconditions: bool,
    brand: Brand<'r>,
}

impl<'r> InitialShow<'r> {
    /// What the engine shows, none where the state prints raw
    pub fn request(&self) -> Option<ShowRequest<'r>> {
        self.alias.then_some(ShowRequest {
            state: 0,
            pair: Pair::Itself,
            trace: TraceSource::WorkerLookup(RecoveredState {
                state: 0,
                lookup: Lookup::Initial,
                brand: PhantomData,
            }),
            pass: AliasPass::Display,
            executor: Executor::Main(MainEnd::InitialFailure),
            brand: PhantomData,
        })
    }

    /// Java threw as TLC wrote the state into its error. That ends the check, so no
    /// counterexample is built and no POSTCONDITION runs
    pub fn threw<R>(self, row: R) -> (R, WitnessEnd<'r, NoValues>) {
        (row, WitnessEnd::NotScheduled)
    }

    /// The row shown, and the counterexample of the raw state, its POSTCONDITIONs next
    pub fn shown<R>(self, row: R) -> (R, WitnessEnd<'r, NoValues>) {
        (
            row,
            WitnessEnd::Ready(Counterexample {
                kind: CounterexampleKind::RawStates(1),
                values: NoValues,
                postconditions: self.postconditions,
                executor: Executor::Main(MainEnd::InitialFailure),
                brand: PhantomData,
            }),
        )
    }
}

impl<'r> Lasso<'r> {
    /// A lasso of `states` states whose first `stem` come before the cycle, closed by
    /// `close`, after which the POSTCONDITIONs follow where `postconditions`. None where
    /// `close` does not go back into the cycle
    pub const fn new(
        stem: usize,
        states: usize,
        close: LassoClose,
        postconditions: bool,
    ) -> Option<Self> {
        if states == 0 || stem > states {
            return None;
        }
        if let LassoClose::BackTo(k) = close
            && (k >= states || k != stem)
        {
            return None;
        }
        Some(Lasso {
            stem,
            states,
            close,
            shape: LivenessTrace::Lasso,
            postconditions,
            brand: PhantomData,
        })
    }

    /// The finite trace of `states` states to a state that violates a safety part of a
    /// temporal property, after which the POSTCONDITIONs follow where `postconditions`. None
    /// for an empty trace
    pub const fn safety_prefix(states: usize, postconditions: bool) -> Option<Self> {
        if states == 0 {
            return None;
        }
        Some(Lasso {
            stem: 0,
            states,
            close: LassoClose::Stutter,
            shape: LivenessTrace::SafetyPrefix,
            postconditions,
            brand: PhantomData,
        })
    }

    /// TLC's liveness printer over the trace, keeping the rows it shows in `rows`. It
    /// recovers the states by running Init and Next again in the order it schedules
    /// ([`LassoNext::Recover`]) between the ALIAS rows, names the violated property, and only
    /// then recovers a cycle's closing step
    pub fn display<B: RowSink>(self, rows: B) -> LassoDisplay<'r, B> {
        LassoDisplay {
            lasso: self,
            next: 0,
            recovered: None,
            named: false,
            closed: false,
            rows,
        }
    }
}

// ------------------------------------------------------------------------------------------
// the printer

/// Which state an ALIAS pairs the shown state with, for its primed variables
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Pair {
    /// The state at this index of the trace
    State(usize),
    /// The shown state itself
    Itself,
}

/// How TLC finds a state's `Trace` where no trace is bound (`TLCExt.getTrace`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Lookup {
    /// An initial state: `<<s>>`
    Initial,
    /// A state the worker recovered from the search's trace: the states up to it
    Stored,
    /// A state the worker rebuilt by equality, which the search's trace does not hold, so
    /// TLC's lookup fails in a way that depends on its worker's state
    Rebuilt,
}

/// The first `len` states of the trace, which TLC binds as `Trace`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RawPrefix<'r> {
    len: usize,
    brand: Brand<'r>,
}

impl RawPrefix<'_> {
    /// How many states, from the first
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether it binds no state
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// A state of the worker's counterexample, which reads `Trace` by TLC's own lookup
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RecoveredState<'r> {
    state: usize,
    lookup: Lookup,
    brand: Brand<'r>,
}

impl RecoveredState<'_> {
    /// The state's index in the trace
    pub const fn state(&self) -> usize {
        self.state
    }

    /// How TLC's lookup finds its trace
    pub const fn lookup(&self) -> Lookup {
        self.lookup
    }
}

/// What `Trace` reads while an ALIAS is evaluated
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceSource<'r> {
    /// The printer binds these states (`Tool.evalAlias` with a trace)
    Supplied(RawPrefix<'r>),
    /// Nothing is bound and TLC looks the state up (`TLCExt.getTrace`)
    WorkerLookup(RecoveredState<'r>),
    /// Nothing is bound on a safety-temporal violation's trace, where TLC's own lookup
    /// (`TLCExt.getTrace`) reads past the states its liveness checker holds
    Unbound,
}

/// Which of TLC's passes over a counterexample evaluates an ALIAS. Each pass performs
/// the ALIAS's effects, its file writes too: the printer showing the trace, then the
/// worker building the counterexample a POSTCONDITION reads, even with no POSTCONDITION
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AliasPass {
    /// The printer, showing a row of the trace
    Display,
    /// The worker, building its counterexample after the printer is done
    Witness,
}

/// One ALIAS evaluation the schedule asks the engine for
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ShowRequest<'r> {
    state: usize,
    pair: Pair,
    trace: TraceSource<'r>,
    pass: AliasPass,
    executor: Executor,
    brand: Brand<'r>,
}

impl<'r> ShowRequest<'r> {
    /// A simulator row is already known, with the next state or itself at the end
    pub fn simulation(state: usize, states: usize) -> Option<Self> {
        (state < states).then(|| Self {
            state,
            pair: if state + 1 < states {
                Pair::State(state + 1)
            } else {
                Pair::Itself
            },
            trace: TraceSource::Supplied(RawPrefix {
                len: state + 1,
                brand: PhantomData,
            }),
            pass: AliasPass::Display,
            executor: Executor::Main(MainEnd::Finished),
            brand: PhantomData,
        })
    }

    /// The index of the state shown
    pub const fn state(&self) -> usize {
        self.state
    }

    /// The state it is paired with
    pub const fn pair(&self) -> Pair {
        self.pair
    }

    /// The index of the state it is paired with
    pub const fn paired(&self) -> usize {
        match self.pair {
            Pair::State(k) => k,
            Pair::Itself => self.state,
        }
    }

    /// What `Trace` reads
    pub const fn trace(&self) -> TraceSource<'r> {
        self.trace
    }

    /// The pass that evaluates it
    pub const fn pass(&self) -> AliasPass {
        self.pass
    }

    /// The thread TLC evaluates this ALIAS on
    pub const fn executor(&self) -> Executor {
        self.executor
    }
}

/// A recovery the printer or the worker makes
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecoveryOp {
    /// The states from the first through `through`, Init's then each successor's, each by
    /// fingerprint (`ConcurrentTLCTrace.getTrace`)
    Prefix { through: usize },
    /// The expanded state at `state`, by fingerprint from the state before it
    Expanded { state: usize },
    /// The successor at `state`, rebuilt by equality from the expanded state
    Successor { state: usize },
}

impl RecoveryOp {
    /// The index of the last state this recovery gives
    pub const fn last(&self) -> usize {
        match *self {
            RecoveryOp::Prefix { through } => through,
            RecoveryOp::Expanded { state } | RecoveryOp::Successor { state } => state,
        }
    }
}

/// Where the printer stands in its schedule
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum At {
    Recover(RecoveryOp),
    Show(usize),
    /// The initial state printed raw
    Raw,
    Done,
}

/// TLC's printer over a finite trace, with the rows shown so far
pub struct Display<'r, B> {
    trace: FiniteTrace,
    builds: Builds,
    at: At,
    /// The state the printer threw on, if it did. The schedule goes on over the states after
    /// it, which TLC neither recovers nor prints, so that a report can still show them
    threw: Option<usize>,
    rows: B,
    brand: Brand<'r>,
}

/// What the printer does next
pub enum DisplayNext<'r, B> {
    /// A recovery the engine makes before anything more is shown
    Recover(PendingRecovery<'r, B>),
    /// A state the engine shows under the ALIAS
    Show(PendingShow<'r, B>),
    /// The initial state, printed raw: the engine pushes its row itself
    Raw(PendingRaw<'r, B>),
    /// The printer is done
    Done(DisplayEnd<'r, B>),
}

/// A recovery the printer waits on
pub struct PendingRecovery<'r, B> {
    display: Display<'r, B>,
    op: RecoveryOp,
}

/// A row the printer waits on
pub struct PendingShow<'r, B> {
    display: Display<'r, B>,
    request: ShowRequest<'r>,
}

/// A raw row the printer waits on
pub struct PendingRaw<'r, B> {
    display: Display<'r, B>,
}

/// A recovery failure the printer cannot go on from in this schedule: one where TLC prints
/// another state than the search's and goes on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnmodeledRecovery(pub RecoveryFailureKind);

impl<'r, B: RowSink> Display<'r, B> {
    fn start(trace: FiniteTrace, builds: Builds, rows: B) -> Self {
        let e = trace.expanded();
        let at = match (e, trace.successor()) {
            (0, None) => At::Raw,
            (0, Some(_)) => At::Show(0),
            (_, _) => At::Recover(RecoveryOp::Prefix { through: e - 1 }),
        };
        Display {
            trace,
            builds,
            at,
            threw: None,
            rows,
            brand: PhantomData,
        }
    }

    /// The trace this printer shows
    pub fn trace(&self) -> FiniteTrace {
        self.trace
    }

    /// What `Trace` reads for the state at `k`: `<<>>` where the expanded state is initial,
    /// else the states up to `k`
    fn supplied(&self, k: usize) -> TraceSource<'r> {
        let len = if self.trace.expanded() == 0 { 0 } else { k + 1 };
        TraceSource::Supplied(RawPrefix {
            len,
            brand: PhantomData,
        })
    }

    /// The state the row at `k` is paired with: the next, the successor, or itself
    fn pair(&self, k: usize) -> Pair {
        if k + 1 < self.trace.states {
            Pair::State(k + 1)
        } else {
            Pair::Itself
        }
    }

    /// The next operation in TLC's order, then the states past one the printer threw on, each
    /// as the search found it
    pub fn next(mut self) -> DisplayNext<'r, B> {
        while self.threw.is_some()
            && let At::Recover(op) = self.at
        {
            self.at = self.after_recover(op);
        }
        match self.at {
            At::Recover(op) => DisplayNext::Recover(PendingRecovery { display: self, op }),
            At::Show(k) => {
                let request = ShowRequest {
                    state: k,
                    pair: self.pair(k),
                    trace: self.supplied(k),
                    pass: AliasPass::Display,
                    executor: Executor::Worker,
                    brand: PhantomData,
                };
                DisplayNext::Show(PendingShow {
                    display: self,
                    request,
                })
            }
            At::Raw => DisplayNext::Raw(PendingRaw { display: self }),
            At::Done => DisplayNext::Done(match self.threw {
                None => DisplayEnd::Complete(Printed {
                    rows: self.rows,
                    builds: self.builds,
                    trace: self.trace,
                    brand: PhantomData,
                }),
                Some(state) => DisplayEnd::Interrupted(
                    PrintedPrefix {
                        rows: self.rows,
                        builds: self.builds,
                        trace: self.trace,
                        brand: PhantomData,
                    },
                    PrinterFailure::Row { state },
                ),
            }),
        }
    }

    /// Where the printer goes once the row at `k` is shown
    fn after_show(&self, k: usize) -> At {
        let e = self.trace.expanded();
        match self.trace.successor() {
            // the prefix's rows, then the expanded state recovered
            _ if k + 1 < e => At::Show(k + 1),
            _ if k + 1 == e => At::Recover(RecoveryOp::Expanded { state: e }),
            Some(s) if k == e => At::Recover(RecoveryOp::Successor { state: s }),
            _ => At::Done,
        }
    }

    /// Where the printer goes once `op` is recovered
    fn after_recover(&self, op: RecoveryOp) -> At {
        match op {
            RecoveryOp::Prefix { .. } => At::Show(0),
            RecoveryOp::Expanded { state } | RecoveryOp::Successor { state } => At::Show(state),
        }
    }
}

impl<'r, B: RowSink> PendingRecovery<'r, B> {
    /// The recovery the engine makes
    pub fn op(&self) -> RecoveryOp {
        self.op
    }

    /// The engine recovered it as the search found it
    pub fn recovered(mut self) -> Display<'r, B> {
        self.display.at = self.display.after_recover(self.op);
        self.display
    }

    /// The engine met `kind` where TLC meets it too, which ends the printing: an exit ends
    /// the run, any other failure that ends the trace lets the worker's walk follow
    pub fn failed(self, kind: RecoveryFailureKind) -> Result<DisplayEnd<'r, B>, UnmodeledRecovery> {
        let d = self.display;
        match kind.tlc_effect() {
            TlcRecoveryEffect::ExitsRun => Ok(DisplayEnd::Exited(ExitFailure { kind })),
            TlcRecoveryEffect::EndsTrace => Ok(DisplayEnd::Interrupted(
                PrintedPrefix {
                    rows: d.rows,
                    builds: d.builds,
                    trace: d.trace,
                    brand: PhantomData,
                },
                PrinterFailure::Recovery { op: self.op, kind },
            )),
            TlcRecoveryEffect::PrintsOther => Err(UnmodeledRecovery(kind)),
        }
    }
}

impl<'r, B: RowSink> PendingShow<'r, B> {
    /// The evaluation the engine makes
    pub fn request(&self) -> ShowRequest<'r> {
        self.request
    }

    /// Whether TLC shows this state, rather than having thrown on one before it
    pub fn printed(&self) -> bool {
        self.display.threw.is_none()
    }

    /// The printer threw as it showed the state, whose row for a report is `row`
    pub fn threw(mut self, row: B::Row) -> Display<'r, B> {
        self.display.threw.get_or_insert(self.request.state);
        self.shown(row)
    }

    /// The engine showed the state as `row`, which joins the printed trace
    pub fn shown(mut self, row: B::Row) -> Display<'r, B> {
        self.display.rows.push(row);
        let k = self.request.state;
        self.display.at = self.display.after_show(k);
        self.display
    }

    /// TLC raises `raised` fingerprinting the state it shows, which it does before it prints
    /// it (`StatePrinter.printInvariantViolationStateTraceState`), so it prints neither this
    /// row nor a later one
    pub fn unshown(self, raised: RaisedKind) -> DisplayEnd<'r, B> {
        let d = self.display;
        DisplayEnd::Unshown(
            PrintedPrefix {
                rows: d.rows,
                builds: d.builds,
                trace: d.trace,
                brand: PhantomData,
            },
            UnshownRow {
                state: self.request.state,
                raised,
            },
        )
    }
}

impl<'r, B: RowSink> PendingRaw<'r, B> {
    /// The printer threw as it showed the state, whose row for a report is `row`
    pub fn threw(mut self, row: B::Row) -> Display<'r, B> {
        self.display.threw = Some(0);
        self.shown(row)
    }

    /// The engine printed the initial state raw as `row`
    pub fn shown(mut self, row: B::Row) -> Display<'r, B> {
        self.display.rows.push(row);
        self.display.at = At::Done;
        self.display
    }
}

/// The rows of a trace the printer showed in full
pub struct Printed<'r, B> {
    rows: B,
    builds: Builds,
    trace: FiniteTrace,
    brand: Brand<'r>,
}

/// The rows the printer showed before a failure ended the printing. Where it threw on a row,
/// that row and those of the states after it follow, which TLC does not print
pub struct PrintedPrefix<'r, B> {
    rows: B,
    builds: Builds,
    trace: FiniteTrace,
    brand: Brand<'r>,
}

/// A failure that ended TLC's printing of the trace, which TLC reports as an exception and
/// goes on from to the worker's walk
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PrinterFailure {
    /// The recovery `op` failed as `kind`
    Recovery {
        op: RecoveryOp,
        kind: RecoveryFailureKind,
    },
    /// Java threw as it wrote the state at `state`, which the trace still holds
    Row { state: usize },
}

/// The state whose row ended TLC's printing of the trace, and the error that did, which TLC
/// reports as an exception and goes on from to the worker's walk
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnshownRow {
    state: usize,
    raised: RaisedKind,
}

impl UnshownRow {
    /// The index of the first state TLC prints no row for
    pub const fn state(&self) -> usize {
        self.state
    }

    /// What fingerprinting it raised
    pub const fn raised(&self) -> RaisedKind {
        self.raised
    }
}

/// A recovery failure on which TLC exits (`System.exit(1)`), running nothing after it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExitFailure {
    kind: RecoveryFailureKind,
}

impl ExitFailure {
    /// How the recovery failed
    pub const fn kind(&self) -> RecoveryFailureKind {
        self.kind
    }
}

/// How TLC's printer ended
pub enum DisplayEnd<'r, B> {
    /// Every state shown
    Complete(Printed<'r, B>),
    /// A failure ended the printing after these rows
    Interrupted(PrintedPrefix<'r, B>, PrinterFailure),
    /// A state TLC could not fingerprint ended the printing after these rows
    Unshown(PrintedPrefix<'r, B>, UnshownRow),
    /// TLC exited in the recovery
    Exited(ExitFailure),
}

impl<'r, B> DisplayEnd<'r, B> {
    /// The rows printed, none where TLC exited, and the worker's walk that follows: `plan`,
    /// which the worker decides from how the printer's recovery ended, where the failure's
    /// worker builds a counterexample at all
    pub fn into_witness(self, plan: WitnessPlan) -> (Option<B>, Witness<'r>) {
        let start = |trace, builds, last| match builds {
            Builds::Counterexample => Witness::start(trace, plan, last),
            Builds::Nothing => Witness::NotScheduled(WitnessEnd::NotScheduled),
        };
        match self {
            DisplayEnd::Complete(p) => (Some(p.rows), start(p.trace, p.builds, true)),
            DisplayEnd::Interrupted(p, failure) => {
                let last = match failure {
                    PrinterFailure::Recovery { .. } => false,
                    PrinterFailure::Row { state } => state + 1 == p.trace.states,
                };
                (Some(p.rows), start(p.trace, p.builds, last))
            }
            DisplayEnd::Unshown(p, row) => {
                let last = row.state + 1 == p.trace.states;
                (Some(p.rows), start(p.trace, p.builds, last))
            }
            DisplayEnd::Exited(_) => (None, Witness::NotScheduled(WitnessEnd::NotScheduled)),
        }
    }
}

// ------------------------------------------------------------------------------------------
// the liveness printer

/// TLC's liveness printer over a lasso or a safety-temporal violation's trace
pub struct LassoDisplay<'r, B> {
    lasso: Lasso<'r>,
    next: usize,
    /// The last state recovered so far, if any
    recovered: Option<usize>,
    named: bool,
    closed: bool,
    rows: B,
}

/// What the liveness printer does next
pub enum LassoNext<'r, B> {
    /// Recover the states it names by running Init and Next again, before the next row
    Recover(PendingLassoRecovery<'r, B>),
    Show(PendingLassoShow<'r, B>),
    /// Every row shown: evaluate the temporal properties again on the trace to name the
    /// violated one
    Name(PendingLassoName<'r, B>),
    /// Recover the action from the last state back into the cycle
    Close(PendingLassoClose<'r, B>),
    /// Every state shown; the counterexample is the raw lasso
    Done(B, WitnessEnd<'r, NoValues>),
}

/// A recovery the printer waits on
pub struct PendingLassoRecovery<'r, B> {
    display: LassoDisplay<'r, B>,
    from: usize,
    through: usize,
}

/// A lasso row the printer waits on
pub struct PendingLassoShow<'r, B> {
    display: LassoDisplay<'r, B>,
    request: ShowRequest<'r>,
}

/// The naming of the violated property the printer waits on
pub struct PendingLassoName<'r, B> {
    display: LassoDisplay<'r, B>,
}

/// The closing step's recovery the printer waits on
pub struct PendingLassoClose<'r, B> {
    display: LassoDisplay<'r, B>,
    to: usize,
}

impl<'r, B: RowSink> LassoDisplay<'r, B> {
    /// The next step in TLC's order. TLC recovers the stem and the cycle's first state
    /// before it shows any row, then each later state just before the row of the state ahead
    /// of it, so row `k` follows the recovery of state `max(stem, k + 1)`, the last state at
    /// most. A safety-temporal violation's trace is one with no stem
    pub fn next(self) -> LassoNext<'r, B> {
        let l = &self.lasso;
        let k = self.next;
        if k < l.states {
            let through = k.saturating_add(1).max(l.stem).min(l.states - 1);
            let from = self.recovered.map_or(0, |r| r + 1);
            if from <= through {
                return LassoNext::Recover(PendingLassoRecovery {
                    display: self,
                    from,
                    through,
                });
            }
            return self.show(k);
        }
        if !self.named {
            return LassoNext::Name(PendingLassoName { display: self });
        }
        if let (LassoClose::BackTo(to), false) = (l.close, self.closed) {
            return LassoNext::Close(PendingLassoClose { display: self, to });
        }
        let kind = match l.shape {
            LivenessTrace::Lasso => CounterexampleKind::Lasso {
                states: l.states,
                close: l.close,
            },
            LivenessTrace::SafetyPrefix => CounterexampleKind::SafetyPrefix(l.states),
        };
        let witness = WitnessEnd::Ready(Counterexample {
            kind,
            values: NoValues,
            postconditions: l.postconditions,
            executor: Executor::Liveness,
            brand: PhantomData,
        });
        LassoNext::Done(self.rows, witness)
    }

    /// The request for row `k`
    fn show(self, k: usize) -> LassoNext<'r, B> {
        let l = &self.lasso;
        let pair = if k + 1 < l.states {
            Pair::State(k + 1)
        } else {
            match l.close {
                LassoClose::BackTo(j) => Pair::State(j),
                LassoClose::Stutter => Pair::Itself,
            }
        };
        let trace = match l.shape {
            // a stem state reads the states before it, a cycle state those up to itself
            LivenessTrace::Lasso => TraceSource::Supplied(RawPrefix {
                len: if k < l.stem { k } else { k + 1 },
                brand: PhantomData,
            }),
            LivenessTrace::SafetyPrefix => TraceSource::Unbound,
        };
        let request = ShowRequest {
            state: k,
            pair,
            trace,
            pass: AliasPass::Display,
            executor: Executor::Liveness,
            brand: PhantomData,
        };
        LassoNext::Show(PendingLassoShow {
            display: self,
            request,
        })
    }
}

impl<'r, B: RowSink> PendingLassoRecovery<'r, B> {
    /// The first state to recover, by Init where it is the first of the trace and otherwise
    /// by Next from the state before it
    pub const fn from(&self) -> usize {
        self.from
    }

    /// The last state to recover
    pub const fn through(&self) -> usize {
        self.through
    }

    /// The engine recovered the states
    pub fn recovered(mut self) -> LassoDisplay<'r, B> {
        self.display.recovered = Some(self.through);
        self.display
    }
}

impl<'r, B: RowSink> PendingLassoShow<'r, B> {
    /// The evaluation the engine makes
    pub fn request(&self) -> ShowRequest<'r> {
        self.request
    }

    /// The engine showed the state as `row`
    pub fn shown(mut self, row: B::Row) -> LassoDisplay<'r, B> {
        self.display.rows.push(row);
        self.display.next += 1;
        self.display
    }
}

impl<'r, B: RowSink> PendingLassoName<'r, B> {
    /// The rows the printer writes once it named the property
    pub const fn rows(&self) -> &B {
        &self.display.rows
    }

    /// Java threw as the printer wrote one of the rows. The liveness checker has no handler
    /// that goes on from it, so TLC neither recovers the closing step nor checks anything after
    pub fn threw(self) -> (B, WitnessEnd<'r, NoValues>) {
        (self.display.rows, WitnessEnd::NotScheduled)
    }

    /// Whether the trace is a safety-temporal violation's, whose naming TLC's liveness
    /// checker runs over a finite trace rather than a lasso
    pub const fn safety_prefix(&self) -> bool {
        matches!(self.display.lasso.shape, LivenessTrace::SafetyPrefix)
    }

    /// The engine named the property
    pub fn named(mut self) -> LassoDisplay<'r, B> {
        self.display.named = true;
        self.display
    }
}

impl<'r, B: RowSink> PendingLassoClose<'r, B> {
    /// The state the cycle steps back to from the last one
    pub const fn to(&self) -> usize {
        self.to
    }

    /// The engine recovered the closing step
    pub fn closed(mut self) -> LassoDisplay<'r, B> {
        self.display.closed = true;
        self.display
    }
}

// ------------------------------------------------------------------------------------------
// the worker's walk and the witness ALIAS

/// The worker's walk once the printer returned
pub enum Witness<'r> {
    /// The worker walks the counterexample in this way
    Walk(PendingWalk<'r>),
    /// It builds no counterexample
    NotScheduled(WitnessEnd<'r, NoValues>),
}

impl<'r> Witness<'r> {
    /// `last` is whether the printer came to show the trace's last state
    fn start(trace: FiniteTrace, plan: WitnessPlan, last: bool) -> Self {
        match plan {
            WitnessPlan::Walk {
                walk,
                alias,
                postconditions,
            } => Witness::Walk(PendingWalk {
                trace,
                walk,
                alias,
                postconditions,
                last,
                brand: PhantomData,
            }),
            WitnessPlan::None => Witness::NotScheduled(WitnessEnd::NotScheduled),
        }
    }
}

/// The worker's walk, which the engine makes
pub struct PendingWalk<'r> {
    trace: FiniteTrace,
    walk: CounterexampleRecovery,
    alias: bool,
    postconditions: bool,
    last: bool,
    brand: Brand<'r>,
}

/// What follows the worker's walk
pub enum WalkEnd<'r, C> {
    /// The ALIAS over the walk's states
    Aliases(WitnessAliases<'r, C>),
    /// The walk ended the schedule: its counterexample of raw states, or its failure
    Done(WitnessEnd<'r, C>),
}

impl<'r> PendingWalk<'r> {
    /// How the worker recovers the counterexample
    pub const fn walk(&self) -> CounterexampleRecovery {
        self.walk
    }

    /// The trace the walk recovers
    pub const fn trace(&self) -> FiniteTrace {
        self.trace
    }

    /// The state whose fingerprint TLC reads before its worker recovers anything, where that is
    /// one the search did not keep. `ConcurrentTLCTrace.getTrace` seeds its random draws anew
    /// from the thread's current state, which the printer's last ALIAS left at the pruned
    /// successor. The worker calls it only for an expanded state that is not initial. Where
    /// the fingerprint fails, so does the walk ([`Self::failed`])
    pub const fn seed(&self) -> Option<usize> {
        match self.trace.end {
            FiniteEnd::Pruned if self.alias && self.last && self.trace.expanded() > 0 => {
                self.trace.successor()
            }
            FiniteEnd::Pruned | FiniteEnd::Stored | FiniteEnd::Expanded => None,
        }
    }

    /// The walk recovered every state, as the search found them; the witness ALIAS follows
    /// where there is one, into `values`
    pub fn recovered<C: RowSink>(self, values: C) -> WalkEnd<'r, C> {
        if !self.alias {
            return WalkEnd::Done(WitnessEnd::Ready(Counterexample {
                kind: CounterexampleKind::RawStates(self.trace.states),
                values,
                postconditions: self.postconditions,
                executor: Executor::Worker,
                brand: PhantomData,
            }));
        }
        // the worker's walk recovers from the trace file the states up to the last it finds
        // by fingerprint, and the rest by equality
        let stored = match self.walk {
            CounterexampleRecovery::KeptSuccessor => self.trace.expanded() + 1,
            CounterexampleRecovery::HeldParent => self.trace.expanded(),
        };
        WalkEnd::Aliases(WitnessAliases {
            trace: self.trace,
            stored,
            next: 0,
            values,
            postconditions: self.postconditions,
            brand: PhantomData,
        })
    }

    /// The walk failed as TLC's does: the worker builds no counterexample and runs no
    /// POSTCONDITION, and TLC reports nothing of it
    pub fn failed<C>(self, kind: RecoveryFailureKind) -> WitnessEnd<'r, C> {
        WitnessEnd::Failed(WorkerWalkFailure { kind })
    }
}

/// The witness ALIAS on each state of the worker's counterexample, in order
pub struct WitnessAliases<'r, C> {
    trace: FiniteTrace,
    stored: usize,
    next: usize,
    values: C,
    postconditions: bool,
    brand: Brand<'r>,
}

/// What the witness ALIAS does next
pub enum AliasNext<'r, C> {
    Evaluate(PendingAlias<'r, C>),
    Done(WitnessEnd<'r, C>),
}

/// A witness ALIAS evaluation the schedule waits on
pub struct PendingAlias<'r, C> {
    aliases: WitnessAliases<'r, C>,
    request: ShowRequest<'r>,
}

impl<'r, C: RowSink> WitnessAliases<'r, C> {
    /// The next evaluation in TLC's order
    pub fn next(self) -> AliasNext<'r, C> {
        let k = self.next;
        if k == self.trace.states {
            return AliasNext::Done(WitnessEnd::Ready(Counterexample {
                kind: CounterexampleKind::Aliased(self.trace.states),
                values: self.values,
                postconditions: self.postconditions,
                executor: Executor::Worker,
                brand: PhantomData,
            }));
        }
        let lookup = if k == 0 {
            Lookup::Initial
        } else if k < self.stored {
            Lookup::Stored
        } else {
            Lookup::Rebuilt
        };
        let pair = if k + 1 < self.trace.states {
            Pair::State(k + 1)
        } else {
            Pair::Itself
        };
        let request = ShowRequest {
            state: k,
            pair,
            trace: TraceSource::WorkerLookup(RecoveredState {
                state: k,
                lookup,
                brand: PhantomData,
            }),
            pass: AliasPass::Witness,
            executor: Executor::Worker,
            brand: PhantomData,
        };
        AliasNext::Evaluate(PendingAlias {
            aliases: self,
            request,
        })
    }
}

impl<'r, C: RowSink> PendingAlias<'r, C> {
    /// The evaluation the engine makes
    pub fn request(&self) -> ShowRequest<'r> {
        self.request
    }

    /// The engine evaluated it to `value`, which joins the counterexample
    pub fn evaluated(mut self, value: C::Row) -> WitnessAliases<'r, C> {
        self.aliases.values.push(value);
        self.aliases.next += 1;
        self.aliases
    }

    /// Java's stack overflowed as the worker evaluated it. TLC reports nothing of that, builds
    /// no counterexample and runs no POSTCONDITION
    pub fn overflowed(self) -> WitnessEnd<'r, C> {
        WitnessEnd::NotScheduled
    }
}

/// How the worker's walk failed
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WorkerWalkFailure {
    kind: RecoveryFailureKind,
}

impl WorkerWalkFailure {
    /// How it failed
    pub const fn kind(&self) -> RecoveryFailureKind {
        self.kind
    }
}

/// A sink for a counterexample of raw states, which holds no values of its own
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoValues;

impl<'r> WitnessEnd<'r, NoValues> {
    /// The same end whose counterexample holds `values`, where the printer's own ALIAS rows
    /// are what it records
    pub fn holding<C>(self, values: C) -> WitnessEnd<'r, C> {
        match self {
            Self::Ready(ce) => WitnessEnd::Ready(Counterexample {
                kind: ce.kind,
                values,
                postconditions: ce.postconditions,
                executor: ce.executor,
                brand: PhantomData,
            }),
            Self::Failed(f) => WitnessEnd::Failed(f),
            Self::NotScheduled => WitnessEnd::NotScheduled,
        }
    }
}

impl RowSink for NoValues {
    type Row = core::convert::Infallible;
    fn push(&mut self, row: Self::Row) {
        match row {}
    }
}

/// What a counterexample's states are
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CounterexampleKind {
    /// The first this many states of the trace, raw
    RawStates(usize),
    /// The witness ALIAS's value on each of this many states, the counterexample's values
    Aliased(usize),
    /// A lasso's raw states, closed as given
    Lasso { states: usize, close: LassoClose },
    /// The states of a safety-temporal violation's trace, which TLC's liveness checker
    /// records under the ALIAS
    SafetyPrefix(usize),
    /// None: the search found no failure
    Empty,
}

/// The counterexample a POSTCONDITION reads (`CounterExample`), which only a finished
/// witness makes
pub struct Counterexample<'r, C> {
    kind: CounterexampleKind,
    values: C,
    postconditions: bool,
    executor: Executor,
    brand: Brand<'r>,
}

impl<'r, C> Counterexample<'r, C> {
    /// What its states are
    pub const fn kind(&self) -> CounterexampleKind {
        self.kind
    }

    /// The witness ALIAS's values, where [`CounterexampleKind::Aliased`]
    pub const fn values(&self) -> &C {
        &self.values
    }

    /// The thread that runs the finalizers over it
    pub const fn executor(&self) -> Executor {
        self.executor
    }

    /// The POSTCONDITIONs that read it, where TLC evaluates them after this end, reading the
    /// totals of a search that counted `counts` on `tlc_workers` of TLC's workers
    pub fn postconditions(
        self,
        tlc_workers: NonZeroU32,
        counts: StopCounts,
    ) -> Option<Postconditions<'r, C>> {
        let totals = Totals::of_stop(tlc_workers, self.executor, counts);
        self.postconditions.then_some(Postconditions {
            counterexample: self,
            totals,
        })
    }
}

/// How the witness ended
pub enum WitnessEnd<'r, C> {
    /// The counterexample, ready for the POSTCONDITIONs
    Ready(Counterexample<'r, C>),
    /// The worker's walk failed, and nothing follows it
    Failed(WorkerWalkFailure),
    /// No counterexample is built
    NotScheduled,
}

// ------------------------------------------------------------------------------------------
// who runs the finalizers

/// The thread TLC runs a check's finalizers on, which decides what an error resolving a cfg
/// name does ([`Executor::on_resolution_failure`]) and which workers' registers a
/// POSTCONDITION's `TLCSet` writes ([`Executor::register_slots`]). Only [`SearchEnd`]'s
/// constructors and [`Postconditions::after_success`] make one
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Executor {
    /// The model checker's main thread (`ModelChecker.doInit`, `ModelChecker.modelCheck`)
    Main(MainEnd),
    /// The worker that met the failure (`Worker.doPostCondition`), inside `Worker.run`'s
    /// handler, which swallows an error once the failure is recorded
    Worker,
    /// A liveness checker's thread (`LiveWorker.printTrace`), which is no worker of the
    /// search
    Liveness,
}

/// Where the main thread runs the finalizers
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MainEnd {
    /// The search finished with no failure
    Finished,
    /// An initial state failed (`ModelChecker.doInit`)
    InitialFailure,
    /// The behaviors of a simulation ended, with a failure or without (`Simulator.simulate`)
    Simulated,
}

/// Which workers' slots a named register write in a finalizer lands in, which only the
/// finalizer's [`Executor`] decides:
///
/// ```compile_fail
/// use warpspec_abi::finalization::{SlotWriter, Slots};
/// let _ = Slots(SlotWriter::All);
/// ```
///
/// ```
/// use warpspec_abi::finalization::{Executor, SlotWriter};
/// assert_eq!(Executor::Worker.register_slots().writer(), SlotWriter::CallerOnly);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Slots(SlotWriter);

impl Slots {
    /// Whose slots the write lands in
    pub const fn writer(self) -> SlotWriter {
        self.0
    }
}

/// Whose slots a named register write lands in (`TLCGetSet.TLCSet`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SlotWriter {
    /// Every worker's: the writer is no worker (`AbstractChecker.setAllNamedValues`)
    All,
    /// The writing worker's own (`IdThread.setNamedRegister`), which with several workers
    /// is the one the schedule had meet the failure
    CallerOnly,
}

/// Why TLC could not resolve a cfg finalizer name as it uses it (`Spec.getPostConditionSpecs`,
/// `Spec.getAliasSpec`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ResolutionFailure {
    /// The spec defines no such name (TLC's 2229)
    Undefined,
    /// Startup replaced the definition by the value it folded to (TLC's 2233)
    Constant,
    /// The definition takes arguments (TLC's 2228)
    Arity,
}

/// Which cfg field a name is resolved for, which TLC's messages name
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FinalizerField {
    Postcondition,
    Alias,
}

impl ResolutionFailure {
    /// TLC's error code for it
    pub const fn code(self) -> u16 {
        match self {
            ResolutionFailure::Undefined => 2229,
            ResolutionFailure::Constant => 2233,
            ResolutionFailure::Arity => 2228,
        }
    }

    /// TLC's message for a name of `field`, as the text before and after the name
    pub const fn message_parts(self, field: FinalizerField) -> (&'static str, &'static str) {
        const NOT_DEFINED: &str =
            " specified in the configuration file\nis not defined in the specification.";
        match (self, field) {
            (ResolutionFailure::Undefined, FinalizerField::Postcondition) => {
                ("The post condition ", NOT_DEFINED)
            }
            (ResolutionFailure::Undefined, FinalizerField::Alias) => ("The alias ", NOT_DEFINED),
            (ResolutionFailure::Constant, FinalizerField::Postcondition) => {
                ("The post condition ", " cannot be a constant.")
            }
            (ResolutionFailure::Constant, FinalizerField::Alias) => {
                ("The alias ", " cannot be a constant.")
            }
            (ResolutionFailure::Arity, FinalizerField::Postcondition) => (
                "TLC requires post condition not to take any argument, but one was given: ",
                "",
            ),
            (ResolutionFailure::Arity, FinalizerField::Alias) => (
                "TLC requires alias not to take any argument, but one was given: ",
                "",
            ),
        }
    }
}

/// What TLC does once resolving a POSTCONDITION fails, which only the executor decides
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Disposition {
    /// The worker's handler catches it and reports nothing: the check keeps its verdict and
    /// no POSTCONDITION is evaluated
    Swallow,
    /// `ModelChecker.doInit` reports it while working on the initial state, or it leaves
    /// `Simulator.simulate`, and TLC exits 151
    Exit151,
    /// The liveness checker reports it as an unexpected exception, and TLC exits 1 with no
    /// totals
    Exit1,
    /// The main thread reports it as an unexpected exception, and TLC exits 255
    Exit255,
}

impl Executor {
    /// What an error resolving a cfg finalizer name does on this thread
    pub const fn on_resolution_failure(self) -> Disposition {
        match self {
            Executor::Main(MainEnd::Finished) => Disposition::Exit255,
            Executor::Main(MainEnd::InitialFailure | MainEnd::Simulated) => Disposition::Exit151,
            Executor::Worker => Disposition::Swallow,
            Executor::Liveness => Disposition::Exit1,
        }
    }

    /// Which workers' slots a named register write in a finalizer lands in
    pub const fn register_slots(self) -> Slots {
        match self {
            Executor::Main(_) | Executor::Liveness => Slots(SlotWriter::All),
            Executor::Worker => Slots(SlotWriter::CallerOnly),
        }
    }
}

// ------------------------------------------------------------------------------------------
// the ALIAS

/// What an ALIAS gave on one state (`Tool.evalAlias`): its value, or the message of the error
/// TLC caught evaluating or resolving it, which TLC shows and keeps in an `_ALIASEvalError`
/// field beside the state's variables rather than stopping
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AliasRow<V, M> {
    Shown(V),
    EvalError(M),
}

// ------------------------------------------------------------------------------------------
// what TLC writes

/// What TLC writes once its search ended, in the order it writes it: what the finalizers
/// print, `P`, among the states of the trace its printer shows and the checks after it. An
/// engine records each as the schedule reaches it, so a renderer places every print by its
/// place among these events and never by a count
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutputEvent<P> {
    /// One `Print` or `PrintT`, from the recovery, an ALIAS or a check
    Print(P),
    /// TLC printed the failure's error header. Its worker prints it before the trace's first
    /// recovery, while an initial state's failure and a liveness counterexample evaluate the
    /// ALIAS on every state they show before it
    Header,
    /// TLC printed "The behavior up to this point is:" (message 2121), after prefix recovery
    /// finishes and before the first trace state's ALIAS runs
    Behavior,
    /// The printer showed the next state of the trace, after the prints its ALIAS made
    Row,
    /// The printer stopped on the error it prints there, before the worker's walk
    Interrupted,
    /// The printer threw on the next state. TLC prints neither it nor any after it, whose rows
    /// follow for a report that shows them
    Threw,
    /// TLC began its post-search checks: what prints after this the checks print
    Checking,
    /// One check ended
    Checked,
}

// ------------------------------------------------------------------------------------------
// the POSTCONDITIONs

/// The POSTCONDITIONs once the search ended, with what they read
pub struct Postconditions<'r, C> {
    counterexample: Counterexample<'r, C>,
    totals: Totals,
}

impl<'r> Postconditions<'r, NoValues> {
    /// The POSTCONDITIONs after a search that found no failure, which read an empty
    /// counterexample and its `counts`, on the main thread
    pub fn after_success(tlc_workers: NonZeroU32, counts: StopCounts) -> Self {
        Self::on_main(MainEnd::Finished, tlc_workers, counts)
    }

    /// The POSTCONDITIONs after a simulation whose behaviors ended with `counts`, on the main
    /// thread whatever ended them
    pub fn after_simulation(tlc_workers: NonZeroU32, counts: StopCounts) -> Self {
        Self::on_main(MainEnd::Simulated, tlc_workers, counts)
    }

    fn on_main(end: MainEnd, tlc_workers: NonZeroU32, counts: StopCounts) -> Self {
        let executor = Executor::Main(end);
        let totals = Totals::of_stop(tlc_workers, executor, counts);
        Postconditions {
            counterexample: Counterexample {
                kind: CounterexampleKind::Empty,
                values: NoValues,
                postconditions: true,
                executor,
                brand: PhantomData,
            },
            totals,
        }
    }
}

/// A POSTCONDITION TLC could not resolve, and what its executor does about it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Unresolved {
    index: usize,
    failure: ResolutionFailure,
    disposition: Disposition,
}

impl Unresolved {
    /// The index of the POSTCONDITION in the cfg's order
    pub const fn index(&self) -> usize {
        self.index
    }

    /// Why it was not resolved
    pub const fn failure(&self) -> ResolutionFailure {
        self.failure
    }

    /// What TLC does about it
    pub const fn disposition(&self) -> Disposition {
        self.disposition
    }
}

/// The predicates ready to evaluate, in TLC's order
pub struct Evaluating<'r, C> {
    counterexample: Counterexample<'r, C>,
    totals: Totals,
    next: usize,
    command: usize,
    possible: usize,
    count: usize,
}

/// A predicate TLC checks once its search ended. TLC's list holds the command line's first,
/// one for each `-dumpTrace` file and `-postCondition` in the order given, then the
/// `_POSSIBLE` checks and the cfg's POSTCONDITIONs
/// (`SpecProcessor.getPostConditionSpecs`, then `Spec.getPostConditionSpecs`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Check {
    /// The command line's at this index: a `-dumpTrace` file's write or a `-postCondition`
    Command(usize),
    /// `_Possible!_CheckName` of the cfg's `_POSSIBLE` predicate at this index
    Possible(usize),
    /// The cfg's POSTCONDITION at this index
    Postcondition(usize),
}

/// What a [`Check`] is to the user, which names it in TLC's errors
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CheckKind {
    TraceDump,
    Possible,
    /// The cfg's or a `-postCondition`
    Postcondition,
}

impl CheckKind {
    /// What the cfg calls it
    pub fn section(self) -> &'static str {
        match self {
            Self::Possible => "_POSSIBLE",
            Self::TraceDump | Self::Postcondition => "POSTCONDITION",
        }
    }
}

/// How one POSTCONDITION evaluated
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Held {
    True,
    False,
    /// Evaluating it raised an error TLC raises too
    Raised,
}

/// What follows a predicate
pub enum PostNext<'r, C> {
    /// The predicate [`Evaluating::current`] names, evaluated next
    Evaluate(Evaluating<'r, C>),
    /// Every predicate held, or this one ended the evaluation
    Done(Option<Check>),
}

impl<'r, C> Postconditions<'r, C> {
    /// What the POSTCONDITIONs read
    pub fn counterexample(&self) -> &Counterexample<'r, C> {
        &self.counterexample
    }

    /// The totals they read
    pub fn totals(&self) -> Totals {
        self.totals
    }

    /// The thread that runs them
    pub fn executor(&self) -> Executor {
        self.counterexample.executor
    }

    /// TLC resolves the whole list before evaluating any (`Spec.getPostConditionSpecs`): the
    /// `command` checks the command line adds, the `possible` `_POSSIBLE` checks startup resolved, then the cfg's
    /// `count` POSTCONDITIONs,
    /// each name as it reaches it. `resolve(k)` resolves the POSTCONDITION at `k`, and the
    /// first that fails ends the resolution as its executor decides, before any check is
    /// evaluated. An `Err` from `resolve` is the engine's own, which ends it with nothing
    /// resolved
    pub fn resolve<E>(
        self,
        command: usize,
        possible: usize,
        count: usize,
        mut resolve: impl FnMut(usize) -> Result<Option<ResolutionFailure>, E>,
    ) -> Result<Resolved<'r, C>, E> {
        for index in 0..count {
            if let Some(failure) = resolve(index)? {
                return Ok(Resolved::Unresolved(Unresolved {
                    index,
                    failure,
                    disposition: self.counterexample.executor.on_resolution_failure(),
                }));
            }
        }
        Ok(Resolved::Evaluating(Evaluating {
            counterexample: self.counterexample,
            totals: self.totals,
            next: 0,
            command,
            possible,
            count,
        }))
    }
}

/// How resolving the cfg's POSTCONDITIONs ended
pub enum Resolved<'r, C> {
    /// Every name stands for a definition, evaluated next in the cfg's order
    Evaluating(Evaluating<'r, C>),
    /// One did not resolve, and none is evaluated
    Unresolved(Unresolved),
}

impl<'r, C> Evaluating<'r, C> {
    /// The predicate evaluated next, none once all are
    pub fn current(&self) -> Option<Check> {
        let Some(i) = self.next.checked_sub(self.command) else {
            return Some(Check::Command(self.next));
        };
        match i.checked_sub(self.possible) {
            None => Some(Check::Possible(i)),
            Some(k) => (k < self.count).then_some(Check::Postcondition(k)),
        }
    }

    /// What the POSTCONDITIONs read
    pub fn counterexample(&self) -> &Counterexample<'r, C> {
        &self.counterexample
    }

    /// The totals they read
    pub fn totals(&self) -> Totals {
        self.totals
    }

    /// The current predicate evaluated as `held`
    pub fn evaluated(mut self, held: Held) -> PostNext<'r, C> {
        let at = self.current();
        match held {
            Held::True => {
                self.next += 1;
                match self.current() {
                    Some(_) => PostNext::Evaluate(self),
                    None => PostNext::Done(None),
                }
            }
            Held::False | Held::Raised => PostNext::Done(at),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::format;
    use std::string::String;
    use std::vec::Vec;

    use super::*;

    #[test]
    fn a_raised_error_finalizes_a_simulation_and_not_a_search() {
        let raised = |before_deadlock, then_deadlocked| CheckEnd::Raised {
            before_deadlock,
            then_deadlocked,
        };
        let follows = |end| {
            [
                CheckMode::Bfs,
                CheckMode::Continue,
                CheckMode::Dfid,
                CheckMode::Simulate,
                CheckMode::Generate,
                CheckMode::Conform,
            ]
            .map(|mode| {
                (
                    finalizers_follow(mode, end),
                    end.counterexample_on_console(mode),
                )
            })
        };
        let (runs, skips) = ((true, true), (false, true));
        // the search records `console |-> FALSE` for the worker that raised
        let (apart, never) = ((true, false), (false, false));
        assert_eq!(
            follows(raised(false, false)),
            [never, never, never, runs, runs, never]
        );
        assert_eq!(
            follows(raised(true, true)),
            [apart, apart, never, runs, runs, never]
        );
        assert_eq!(
            follows(CheckEnd::InitIncomplete),
            [runs, runs, skips, skips, skips, skips]
        );
        assert_eq!(
            follows(CheckEnd::LivenessViolated),
            [runs, runs, skips, runs, runs, skips]
        );
    }

    #[derive(Default)]
    struct Rows(Vec<(usize, usize, Option<usize>)>);

    impl RowSink for Rows {
        type Row = (usize, usize, Option<usize>);
        fn push(&mut self, row: Self::Row) {
            self.0.push(row);
        }
    }

    /// The printer's operations in order, as `R(k)` for a recovery ending at `k` and
    /// `(state, paired, Trace length)` for a row, with the rows it kept
    fn schedule(trace: FiniteTrace, fail_at: Option<usize>) -> (Vec<std::string::String>, Rows) {
        let mut ops = Vec::new();
        let mut d = WorkerFailure::new(trace).display(Rows::default());
        loop {
            match d.next() {
                DisplayNext::Recover(r) => {
                    ops.push(std::format!("R{}", r.op().last()));
                    if fail_at == Some(r.op().last()) {
                        match r
                            .failed(RecoveryFailureKind::EvalFault(crate::RaisedKind::Assert))
                            .expect("a modeled failure")
                        {
                            DisplayEnd::Interrupted(p, _) => return (ops, p.rows),
                            DisplayEnd::Complete(_)
                            | DisplayEnd::Unshown(..)
                            | DisplayEnd::Exited(_) => {
                                panic!("an interrupted printer")
                            }
                        }
                    }
                    d = r.recovered();
                }
                DisplayNext::Show(s) => {
                    let q = s.request();
                    let len = match q.trace() {
                        TraceSource::Supplied(p) => Some(p.len()),
                        TraceSource::WorkerLookup(_) | TraceSource::Unbound => None,
                    };
                    assert_eq!(q.pass(), AliasPass::Display);
                    ops.push(std::format!("S{}", q.state()));
                    d = s.shown((q.state(), q.paired(), len));
                }
                DisplayNext::Raw(r) => {
                    ops.push("raw".into());
                    d = r.shown((0, 0, None));
                }
                DisplayNext::Done(DisplayEnd::Complete(p)) => return (ops, p.rows),
                DisplayNext::Done(_) => panic!("a complete printer"),
            }
        }
    }

    #[test]
    fn the_printer_recovers_the_whole_prefix_before_showing_it() {
        let five = FiniteTrace::new(5, FiniteEnd::Stored).unwrap();
        let (ops, rows) = schedule(five, None);
        assert_eq!(ops, ["R2", "S0", "S1", "S2", "R3", "S3", "R4", "S4"]);
        assert_eq!(
            rows.0,
            [
                (0, 1, Some(1)),
                (1, 2, Some(2)),
                (2, 3, Some(3)),
                (3, 4, Some(4)),
                (4, 4, Some(5))
            ]
        );
    }

    #[test]
    fn an_initial_expanded_state_is_shown_before_its_successor_is_rebuilt() {
        let two = FiniteTrace::new(2, FiniteEnd::Stored).unwrap();
        let (ops, rows) = schedule(two, None);
        assert_eq!(ops, ["S0", "R1", "S1"]);
        assert_eq!(rows.0, [(0, 1, Some(0)), (1, 1, Some(0))]);
        let dead = FiniteTrace::new(1, FiniteEnd::Expanded).unwrap();
        assert_eq!(schedule(dead, None).0, ["raw"]);
    }

    #[test]
    fn a_deadlocked_state_pairs_with_itself() {
        let three = FiniteTrace::new(3, FiniteEnd::Expanded).unwrap();
        let (ops, rows) = schedule(three, None);
        assert_eq!(ops, ["R1", "S0", "S1", "R2", "S2"]);
        assert_eq!(rows.0[2], (2, 2, Some(3)));
    }

    #[test]
    fn a_failed_rebuild_keeps_only_the_rows_shown_before_it() {
        let two = FiniteTrace::new(2, FiniteEnd::Stored).unwrap();
        let (ops, rows) = schedule(two, Some(1));
        assert_eq!(ops, ["S0", "R1"]);
        assert_eq!(rows.0.len(), 1);
    }

    /// A state the printer throws on ends the recoveries, while the states after it still get
    /// rows, marked as ones TLC does not print, and the trace ends at that state
    #[test]
    fn a_thrown_row_ends_the_recoveries_and_keeps_the_rows() {
        for (throws_at, ops) in [
            (0, &["R1", "S0!", "S1", "S2"][..]),
            (1, &["R1", "S0", "S1!", "S2"]),
            (2, &["R1", "S0", "S1", "R2", "S2!"]),
        ] {
            let three = FiniteTrace::new(3, FiniteEnd::Expanded).unwrap();
            let mut d = WorkerFailure::new(three).display(Rows::default());
            let mut seen = Vec::new();
            let end = loop {
                match d.next() {
                    DisplayNext::Recover(r) => {
                        seen.push(std::format!("R{}", r.op().last()));
                        d = r.recovered();
                    }
                    DisplayNext::Show(s) => {
                        let (k, paired) = (s.request().state(), s.request().paired());
                        assert_eq!(s.printed(), k <= throws_at);
                        seen.push(std::format!(
                            "S{k}{}",
                            if k == throws_at { "!" } else { "" }
                        ));
                        d = match k == throws_at {
                            true => s.threw((k, paired, None)),
                            false => s.shown((k, paired, None)),
                        };
                    }
                    DisplayNext::Raw(_) => panic!("three states"),
                    DisplayNext::Done(end) => break end,
                }
            };
            assert_eq!(seen, ops);
            let DisplayEnd::Interrupted(rows, failure) = end else {
                panic!("a printer that threw")
            };
            assert_eq!(rows.rows.0.len(), 3);
            assert_eq!(failure, PrinterFailure::Row { state: throws_at });
        }
    }

    /// Prints `trace` up to state `at`, which TLC cannot fingerprint, and starts the worker
    fn unshown(trace: FiniteTrace, at: usize, plan: WitnessPlan) -> (usize, Witness<'static>) {
        let mut d = WorkerFailure::new(trace).display(Rows::default());
        loop {
            d = match d.next() {
                DisplayNext::Recover(r) => r.recovered(),
                DisplayNext::Show(s) if s.request().state() == at => {
                    let end = s.unshown(crate::RaisedKind::Core);
                    let DisplayEnd::Unshown(_, row) = &end else {
                        panic!("an unshown row")
                    };
                    assert_eq!((row.state(), row.raised()), (at, crate::RaisedKind::Core));
                    let (rows, witness) = end.into_witness(plan);
                    return (rows.expect("the rows before it").0.len(), witness);
                }
                DisplayNext::Show(s) => {
                    let q = s.request();
                    s.shown((q.state(), q.paired(), None))
                }
                DisplayNext::Raw(_) | DisplayNext::Done(_) => panic!("state {at} first"),
            }
        }
    }

    #[test]
    fn a_state_with_no_fingerprint_ends_the_rows_but_not_the_worker() {
        let plan = |alias| WitnessPlan::Walk {
            walk: CounterexampleRecovery::KeptSuccessor,
            alias,
            postconditions: true,
        };
        let pruned = FiniteTrace::new(5, FiniteEnd::Pruned).unwrap();
        for at in 0..5 {
            for alias in [false, true] {
                let (rows, witness) = unshown(pruned, at, plan(alias));
                assert_eq!(rows, at);
                let Witness::Walk(walk) = witness else {
                    panic!("the worker walks the trace")
                };
                // only an ALIAS of the last state leaves the thread at the pruned successor
                let seed = (alias && at == 4).then_some(4);
                assert_eq!(walk.seed(), seed, "state {at}, ALIAS {alias}");
            }
        }
        let (rows, witness) = unshown(pruned, 4, WitnessPlan::None);
        assert_eq!(rows, 4);
        assert!(matches!(witness, Witness::NotScheduled(_)));
    }

    #[test]
    fn the_worker_seeds_from_a_pruned_successor_of_a_later_state_only() {
        let plan = WitnessPlan::Walk {
            walk: CounterexampleRecovery::KeptSuccessor,
            alias: true,
            postconditions: true,
        };
        for (states, end, seed) in [
            (3, FiniteEnd::Pruned, Some(2)),
            (2, FiniteEnd::Pruned, None),
            (3, FiniteEnd::Stored, None),
        ] {
            let trace = FiniteTrace::new(states, end).unwrap();
            let Witness::Walk(walk) = unshown(trace, states - 1, plan).1 else {
                panic!("the worker walks the trace")
            };
            assert_eq!(walk.seed(), seed, "{states} states ending {end:?}");
        }
    }

    #[test]
    fn a_missing_transition_exits_with_no_witness() {
        let two = FiniteTrace::new(3, FiniteEnd::Stored).unwrap();
        let walk = WitnessPlan::Walk {
            walk: CounterexampleRecovery::KeptSuccessor,
            alias: true,
            postconditions: true,
        };
        let DisplayNext::Recover(r) = WorkerFailure::new(two).display(Rows::default()).next()
        else {
            panic!("a recovery first")
        };
        let end = r
            .failed(RecoveryFailureKind::NoMatchingTransition)
            .expect("modeled");
        let (rows, witness) = end.into_witness(walk);
        assert!(rows.is_none());
        assert!(matches!(
            witness,
            Witness::NotScheduled(WitnessEnd::NotScheduled)
        ));
    }

    #[test]
    fn the_witness_alias_looks_up_stored_states_and_refuses_rebuilt_ones() {
        let three = FiniteTrace::new(3, FiniteEnd::Stored).unwrap();
        let walk = PendingWalk {
            trace: three,
            walk: CounterexampleRecovery::KeptSuccessor,
            alias: true,
            postconditions: true,
            last: true,
            brand: PhantomData,
        };
        let WalkEnd::Aliases(mut a) = walk.recovered(Rows::default()) else {
            panic!("aliases")
        };
        let mut lookups = Vec::new();
        let cx = loop {
            match a.next() {
                AliasNext::Evaluate(p) => {
                    let q = p.request();
                    let TraceSource::WorkerLookup(s) = q.trace() else {
                        panic!("a worker lookup")
                    };
                    lookups.push((s.lookup(), q.paired(), q.pass()));
                    a = p.evaluated((q.state(), q.paired(), None));
                }
                AliasNext::Done(WitnessEnd::Ready(cx)) => break cx,
                AliasNext::Done(_) => panic!("ready"),
            }
        };
        assert_eq!(
            lookups,
            [
                (Lookup::Initial, 1, AliasPass::Witness),
                (Lookup::Stored, 2, AliasPass::Witness),
                (Lookup::Rebuilt, 2, AliasPass::Witness)
            ]
        );
        assert_eq!(cx.kind(), CounterexampleKind::Aliased(3));
    }

    /// TLC 2026.11.28's order, one worker: its liveness printer recovers the stem and the
    /// cycle's first state before any row, each later state before the row of the one ahead
    /// of it, then names the property and recovers the closing step last
    #[test]
    fn the_liveness_printer_recovers_between_its_rows() {
        let order = |lasso: Lasso<'_>| {
            let mut d = lasso.display(Rows::default());
            let mut out = Vec::new();
            let cx = loop {
                match d.next() {
                    LassoNext::Recover(r) => {
                        out.push(format!("R{}-{}", r.from(), r.through()));
                        d = r.recovered();
                    }
                    LassoNext::Show(s) => {
                        let q = s.request();
                        out.push(format!("S{}>{}", q.state(), q.paired()));
                        d = s.shown((q.state(), q.paired(), None));
                    }
                    LassoNext::Name(n) => {
                        out.push(format!("N{}", u8::from(n.safety_prefix())));
                        d = n.named();
                    }
                    LassoNext::Close(c) => {
                        out.push(format!("C{}", c.to()));
                        d = c.closed();
                    }
                    LassoNext::Done(_, WitnessEnd::Ready(cx)) => break cx,
                    LassoNext::Done(..) => panic!("a counterexample"),
                }
            };
            (out.join(" "), cx.kind())
        };
        let lasso = |stem, states, close| Lasso::new(stem, states, close, true).unwrap();
        assert_eq!(
            order(lasso(2, 5, LassoClose::BackTo(2))),
            (
                String::from("R0-2 S0>1 S1>2 R3-3 S2>3 R4-4 S3>4 S4>2 N0 C2"),
                CounterexampleKind::Lasso {
                    states: 5,
                    close: LassoClose::BackTo(2)
                }
            )
        );
        assert_eq!(
            order(lasso(0, 3, LassoClose::BackTo(0))).0,
            "R0-1 S0>1 R2-2 S1>2 S2>0 N0 C0"
        );
        assert_eq!(
            order(lasso(2, 3, LassoClose::Stutter)).0,
            "R0-2 S0>1 S1>2 S2>2 N0"
        );
        assert_eq!(order(lasso(0, 1, LassoClose::Stutter)).0, "R0-0 S0>0 N0");
        let safety = Lasso::safety_prefix(3, true).unwrap();
        assert_eq!(
            order(safety),
            (
                String::from("R0-1 S0>1 R2-2 S1>2 S2>2 N1"),
                CounterexampleKind::SafetyPrefix(3)
            )
        );
        assert!(Lasso::safety_prefix(0, true).is_none());
        let LassoNext::Recover(r) = Lasso::safety_prefix(1, false)
            .unwrap()
            .display(Rows::default())
            .next()
        else {
            panic!("the initial state's recovery");
        };
        let LassoNext::Show(s) = r.recovered().next() else {
            panic!("a row");
        };
        assert_eq!(s.request().trace(), TraceSource::Unbound);
    }

    #[test]
    fn a_lasso_stem_state_reads_the_states_before_it() {
        let lasso = Lasso::new(1, 3, LassoClose::BackTo(1), true).unwrap();
        let mut d = lasso.display(Rows::default());
        let rows = loop {
            match d.next() {
                LassoNext::Show(s) => {
                    let q = s.request();
                    let TraceSource::Supplied(p) = q.trace() else {
                        panic!("supplied")
                    };
                    assert_eq!(q.pass(), AliasPass::Display);
                    d = s.shown((q.state(), q.paired(), Some(p.len())));
                }
                LassoNext::Recover(r) => d = r.recovered(),
                LassoNext::Name(n) => d = n.named(),
                LassoNext::Close(c) => d = c.closed(),
                LassoNext::Done(rows, _) => break rows,
            }
        };
        assert_eq!(rows.0, [(0, 1, Some(0)), (1, 2, Some(2)), (2, 1, Some(3))]);
        let cycle = Lasso::new(0, 2, LassoClose::BackTo(0), true).unwrap();
        let mut d = cycle.display(Rows::default());
        let rows = loop {
            match d.next() {
                LassoNext::Show(s) => {
                    let q = s.request();
                    let TraceSource::Supplied(p) = q.trace() else {
                        panic!("supplied")
                    };
                    assert_eq!(q.pass(), AliasPass::Display);
                    d = s.shown((q.state(), q.paired(), Some(p.len())));
                }
                LassoNext::Recover(r) => d = r.recovered(),
                LassoNext::Name(n) => d = n.named(),
                LassoNext::Close(c) => d = c.closed(),
                LassoNext::Done(rows, _) => break rows,
            }
        };
        assert_eq!(rows.0, [(0, 1, Some(1)), (1, 0, Some(2))]);
        // an initial state prints its one row on the main thread, which builds no witness
        let shown = InitialFailure::new(true, false).show().request();
        assert_eq!(shown.map(|q| q.pass()), Some(AliasPass::Display));
    }

    /// The disposition of a resolution failure on each search end, through the constructors
    /// that make the end's executor
    #[test]
    fn a_resolution_failure_follows_the_executor_of_each_end() {
        let one = NonZeroU32::new(1).unwrap();
        let counts = SearchCounts {
            generated: 2,
            distinct: 1,
            queue: 0,
            diameter: 1,
            initial: 1,
            duration: 0,
        };
        let constant_at_one = |k| Ok::<_, ()>((k == 1).then_some(ResolutionFailure::Constant));
        let disposition = |post: Postconditions<'_, _>| match post.resolve(0, 0, 2, constant_at_one)
        {
            Ok(Resolved::Unresolved(u)) => Some((u.index(), u.failure(), u.disposition())),
            Ok(Resolved::Evaluating(_)) | Err(()) => None,
        };
        assert_eq!(
            disposition(Postconditions::after_success(
                one,
                StopCounts::AtStop(counts)
            )),
            Some((1, ResolutionFailure::Constant, Disposition::Exit255))
        );
        assert_eq!(
            disposition(Postconditions::after_simulation(
                one,
                StopCounts::AtStop(counts)
            )),
            Some((1, ResolutionFailure::Constant, Disposition::Exit151))
        );
        // an initial state's failure, on the main thread
        let (_, end) = InitialFailure::new(false, true).show().shown(());
        let WitnessEnd::Ready(cx) = end else {
            panic!("a counterexample")
        };
        assert_eq!(cx.executor(), Executor::Main(MainEnd::InitialFailure));
        assert_eq!(
            disposition(
                cx.postconditions(one, StopCounts::AtStop(counts))
                    .expect("postconditions follow")
            ),
            Some((1, ResolutionFailure::Constant, Disposition::Exit151))
        );
        // a lasso, on a liveness thread
        let mut d = Lasso::new(0, 1, LassoClose::Stutter, true)
            .unwrap()
            .display(Rows::default());
        let cx = loop {
            match d.next() {
                LassoNext::Show(s) => d = s.shown((0, 0, None)),
                LassoNext::Recover(r) => d = r.recovered(),
                LassoNext::Name(n) => d = n.named(),
                LassoNext::Close(c) => d = c.closed(),
                LassoNext::Done(_, WitnessEnd::Ready(cx)) => break cx,
                LassoNext::Done(..) => panic!("a counterexample"),
            }
        };
        assert_eq!(
            disposition(
                cx.postconditions(one, StopCounts::AtStop(counts))
                    .expect("postconditions follow")
            ),
            Some((1, ResolutionFailure::Constant, Disposition::Exit1))
        );
        // a worker's failure
        let walk = PendingWalk {
            trace: FiniteTrace::new(2, FiniteEnd::Stored).unwrap(),
            walk: CounterexampleRecovery::KeptSuccessor,
            alias: false,
            postconditions: true,
            last: true,
            brand: PhantomData,
        };
        let WalkEnd::Done(WitnessEnd::Ready(cx)) = walk.recovered(NoValues) else {
            panic!("a raw counterexample")
        };
        assert_eq!(
            cx.executor().register_slots().writer(),
            SlotWriter::CallerOnly
        );
        assert_eq!(
            disposition(
                cx.postconditions(one, StopCounts::AtStop(counts))
                    .expect("postconditions follow")
            ),
            Some((1, ResolutionFailure::Constant, Disposition::Swallow))
        );
        assert_eq!(
            Executor::Liveness.register_slots().writer(),
            SlotWriter::All
        );
        // Every ALIAS ShowRequest carries its single-owner Executor from the schedule
        let init_req = InitialFailure::new(true, true)
            .show()
            .request()
            .expect("initial failure alias request");
        assert_eq!(init_req.executor(), Executor::Main(MainEnd::InitialFailure));
        let LassoNext::Recover(first) = Lasso::new(0, 1, LassoClose::Stutter, true)
            .expect("1-state lasso")
            .display(Rows::default())
            .next()
        else {
            panic!("expected the initial state's recovery");
        };
        let LassoNext::Show(lasso_pending) = first.recovered().next() else {
            panic!("expected lasso show request");
        };
        assert_eq!(lasso_pending.request().executor(), Executor::Liveness);
        let DisplayNext::Show(worker_pending) =
            WorkerFailure::new(FiniteTrace::new(2, FiniteEnd::Stored).expect("2-state trace"))
                .display(Rows::default())
                .next()
        else {
            panic!("expected worker display show request");
        };
        assert_eq!(worker_pending.request().executor(), Executor::Worker);
        let witness_walk = PendingWalk {
            trace: FiniteTrace::new(2, FiniteEnd::Stored).unwrap(),
            walk: CounterexampleRecovery::KeptSuccessor,
            alias: true,
            postconditions: true,
            last: true,
            brand: PhantomData,
        };
        let WalkEnd::Aliases(aliases) = witness_walk.recovered(Rows::default()) else {
            panic!("expected witness aliases");
        };
        let AliasNext::Evaluate(witness_pending) = aliases.next() else {
            panic!("expected witness alias evaluation");
        };
        assert_eq!(witness_pending.request().executor(), Executor::Worker);
    }

    /// A worker's or liveness thread's stop has TLC's totals only with one worker
    #[test]
    fn totals_are_exact_only_where_no_schedule_decides_them() {
        let counts = SearchCounts {
            generated: 5100,
            distinct: 5001,
            queue: 4900,
            diameter: 2,
            initial: 1,
            duration: 0,
        };
        let [one, four] = [1, 4].map(|n| NonZeroU32::new(n).unwrap());
        for executor in [Executor::Worker, Executor::Liveness] {
            assert_eq!(
                Totals::of_stop(one, executor, StopCounts::AtStop(counts))
                    .exact()
                    .map(|t| (t.generated(), t.queue())),
                Ok((5100, 4900))
            );
            assert_eq!(
                Totals::of_stop(four, executor, StopCounts::AtStop(counts))
                    .exact()
                    .err(),
                Some(TotalsUnavailable::ParallelStop)
            );
        }
        for end in [
            MainEnd::Finished,
            MainEnd::InitialFailure,
            MainEnd::Simulated,
        ] {
            assert!(
                Totals::of_stop(four, Executor::Main(end), StopCounts::AtStop(counts))
                    .exact()
                    .is_ok()
            );
        }
    }

    /// Counts from the start of a level, or none, never read as TLC's totals, on any
    /// executor or schedule, and a single total reads as the whole record does
    #[test]
    fn level_start_and_uncounted_totals_never_read_as_exact() {
        let counts = SearchCounts {
            generated: 7,
            distinct: 5,
            queue: 3,
            diameter: 2,
            initial: 1,
            duration: 0,
        };
        let [one, four] = [1, 4].map(|n| NonZeroU32::new(n).unwrap());
        let executors = [
            Executor::Worker,
            Executor::Liveness,
            Executor::Main(MainEnd::Finished),
            Executor::Main(MainEnd::InitialFailure),
            Executor::Main(MainEnd::Simulated),
        ];
        for workers in [one, four] {
            for executor in executors {
                let level = Totals::of_stop(workers, executor, StopCounts::LevelStart(counts));
                assert_eq!(level.exact().err(), Some(TotalsUnavailable::LevelStart));
                let Totals::LevelStart(diagnostic) = level else {
                    panic!("level-start counts stay a diagnostic");
                };
                assert_eq!(diagnostic.diagnostic(), &counts);
                let none = Totals::of_stop(workers, executor, StopCounts::NotCounted);
                assert_eq!(none.exact().err(), Some(TotalsUnavailable::NotCounted));
                for stat in [
                    Stat::Generated,
                    Stat::Distinct,
                    Stat::Queue,
                    Stat::Diameter,
                    Stat::Initial,
                    Stat::Duration,
                ] {
                    assert_eq!(level.stat(stat), Err(TotalsUnavailable::LevelStart));
                    assert_eq!(none.stat(stat), Err(TotalsUnavailable::NotCounted));
                }
            }
        }
        let exact = Totals::of_stop(one, Executor::Worker, StopCounts::AtStop(counts));
        let record = exact.exact().expect("one worker's stop is TLC's");
        for (stat, want) in [
            (Stat::Generated, 7),
            (Stat::Distinct, 5),
            (Stat::Queue, 3),
            (Stat::Diameter, 2),
            (Stat::Initial, 1),
            (Stat::Duration, 0),
        ] {
            assert_eq!(exact.stat(stat), Ok(want));
            assert_eq!(record.get(stat), want);
        }
        assert_eq!(Stat::of_key("generated"), Some(Stat::Generated));
        assert_eq!(
            Stat::of_key("initial"),
            None,
            "only TLCGet(\"stats\") reads it"
        );
    }

    #[test]
    fn postconditions_stop_at_the_first_that_does_not_hold() {
        let four = NonZeroU32::new(4).unwrap();
        let counts = SearchCounts {
            generated: 2,
            distinct: 1,
            queue: 0,
            diameter: 1,
            initial: 1,
            duration: 0,
        };
        let Ok(Resolved::Evaluating(e)) = Postconditions::after_success(
            four,
            StopCounts::AtStop(counts),
        )
        .resolve(0, 0, 3, |_| Ok::<_, ()>(None)) else {
            panic!("definitions")
        };
        assert_eq!(e.current(), Some(Check::Postcondition(0)));
        let PostNext::Evaluate(e) = e.evaluated(Held::True) else {
            panic!("a second")
        };
        assert!(matches!(
            e.evaluated(Held::False),
            PostNext::Done(Some(Check::Postcondition(1)))
        ));
        // the command line's and the `_POSSIBLE` checks come first, and a POSTCONDITION that does not resolve
        // leaves them unevaluated
        let mut resolved = Vec::new();
        let Ok(Resolved::Evaluating(mut e)) =
            Postconditions::after_success(four, StopCounts::AtStop(counts)).resolve(1, 2, 1, |k| {
                resolved.push(k);
                Ok::<_, ()>(None)
            })
        else {
            panic!("definitions")
        };
        assert_eq!(resolved, [0]);
        let mut order = Vec::new();
        while let Some(check) = e.current() {
            order.push(check);
            match e.evaluated(Held::True) {
                PostNext::Evaluate(next) => e = next,
                PostNext::Done(at) => {
                    assert_eq!(at, None);
                    break;
                }
            }
        }
        assert_eq!(
            order,
            [
                Check::Command(0),
                Check::Possible(0),
                Check::Possible(1),
                Check::Postcondition(0)
            ]
        );
        let missing = |_| Ok::<_, ()>(Some(ResolutionFailure::Undefined));
        assert!(matches!(
            Postconditions::after_success(four, StopCounts::AtStop(counts)).resolve(1, 2, 1, missing),
            Ok(Resolved::Unresolved(u)) if u.index() == 0
        ));
    }

    #[test]
    fn the_reporting_diameter_is_never_below_one() {
        assert_eq!(reporting_diameter(0), 1);
        assert_eq!(reporting_diameter(1), 1);
        assert_eq!(reporting_diameter(5), 5);
    }

    #[test]
    fn stats_narrowing_matches_tlc_narrow_to_int_value() {
        assert_eq!(narrow_stat_u64(0), 0);
        assert_eq!(narrow_stat_u64(i32::MAX as u64), i64::from(i32::MAX));
        assert_eq!(narrow_stat_u64(i32::MAX as u64 + 1), -1);
        assert_eq!(narrow_stat_u64(u64::MAX), -1);
    }
}
