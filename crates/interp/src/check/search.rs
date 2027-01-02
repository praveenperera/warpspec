//! The search itself: its state, how far it may go, and how it starts and ends

use std::cell::Cell;
use std::time::Instant;

use warpspec_abi::check_order::{CycleSearch, TemporalGraph};
use warpspec_abi::trace_recovery::{InvariantSite, TraceFailure};
use warpspec_sema::hir::Expr;
use warpspec_sema::startup::UnderSymmetry;

use crate::diag::LiveSteps;
use crate::error::{Fault, R};
use crate::eval::{Effects, Machine};
use crate::finalize::{Finalized, LassoStates, PrefixStates};
use crate::live::{self, Nodes, Recorder};
use crate::load::Program;
use crate::memory::BudgetedVec;
use crate::par;
use crate::startup::ResolvedChecks;
use crate::startup::Started;
use crate::value::Cancel;

use crate::check::Found;
use crate::check::PrintLog;
use crate::check::judge::Checks;
use crate::check::limits::{Limits, Progress};
use crate::check::liveness_step::{Unrecorded, Unreduced, unreduced_liveness};
use crate::check::recovery::view::ViewReplay;
use crate::check::recovery::{Ending, Finalizing, PrintedPrefix};
use crate::check::report::Trace;
use crate::check::stop::{Stop, stop};
use crate::check::store::{Node, Pool, Seen};
use crate::check::symmetry::Permutations;
use crate::check::verdict::{NextCause, PropertyKind, Verdict};
use crate::check::witness::SearchTotals;
use crate::check::witness::claim::WireReplay;
use crate::check::witness::claimed::Claimed;
use crate::check::witness::{Evidence, Live, mismatch};

pub(super) struct Search<'m, 'p, E> {
    /// Random stream at the start of Init, before any state expansion reseeds it
    pub(super) init_rng: u64,
    pub(super) m: &'m Machine<'p>,
    pub(super) prog: &'p Program,
    pub(super) props: &'m ResolvedChecks<'p>,
    /// The initial predicate
    pub(super) init: &'p Expr,
    pub(super) nodes: BudgetedVec<Node>,
    pub(super) seen: Seen,
    pub(super) pool: Pool,
    pub(super) perms: Permutations,
    pub(super) stats: SearchTotals,
    pub(super) limits: Limits,
    /// The limit the search passed
    pub(super) limit: Option<String>,
    /// Whether the search stopped at the end of a level that passed the `--slots` bound
    pub(super) full: bool,
    /// Whether the search kept a distinct state past the `--slots` bound, which it checks as
    /// TLC does to the level's end before it stops with `table full`
    pub(super) past_slots: bool,
    /// States kept since the memory the process holds was last read
    pub(super) since_measured: u32,
    /// The successor the search could take no fingerprint of, where it stops
    pub(super) unprinted: Option<crate::list::List<crate::value::Value>>,
    /// The state graph the liveness checks search, recorded when the program has any
    pub(super) live: Option<Recorder<'p>>,
    /// Why the search records no graph to run TLC's liveness step on, though it checks
    /// temporal PROPERTIES
    pub(super) unrecorded: Option<Unrecorded<'p>>,
    /// What each phase of the check may do
    pub(super) exec: crate::uses::ExecutionPlan,
    /// What the search checks
    pub(super) checks: Checks,
    /// State dump and per-action coverage (`--dump-dot`, `--dump-states`, `--coverage`)
    pub(super) graph: Option<crate::diag::Graph>,
    /// Failure collector (`--continue`)
    pub(super) cont: Option<crate::diag::ContinueTracker>,
    /// What a run that finalizes in the interpreter keeps of the trace
    pub(super) finalizing: Option<Finalizing>,
    /// The path of the safety-temporal violation the search met, for a caller to finalize
    pub(super) prefix: Option<PrefixStates>,
    /// Where TLC's printing of the trace recovered last ended early
    pub(super) interrupted: Cell<Option<PrintedPrefix>>,
    /// What the run has to agree with
    pub(super) evidence: E,
    pub(super) dfid: Option<warpspec_abi::dfid::Traversal<()>>,
    /// The counts at the state being checked, until its row settles into `stats`
    pub(super) row: Option<RowCounts>,
}

/// What TLC counted when it checks a state a search may go on from, before the whole row that
/// gave it is counted in [`Stats`](crate::check::Stats)
#[derive(Clone, Copy)]
pub(super) struct RowCounts {
    /// States generated since the last settled row, this one included
    pub(super) generated: u64,
    pub(super) queue: u64,
}

/// How far the original machine may search
pub(crate) enum SearchInput<T> {
    Full,
    Dfid(std::num::NonZeroU32),
    /// Check Init in order, then stop at the boundary the selected backend cannot cross
    InitialOnly,
    Compiled(T),
}

/// Trace finalization and raw rows to verify before ALIAS
pub(crate) struct TraceRequest {
    pub finalizing: Option<Finalizing>,
    pub input: SearchInput<Box<WireReplay>>,
}

/// The search that follows a startup that left it `started`, with the trace `finalizing` asks it
/// to keep
pub(crate) fn run_started<'a, F: FnMut(Progress)>(
    m: &Machine<'a>,
    prog: &'a Program,
    started: Started<'a>,
    limits: Limits,
    progress: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F,
    request: TraceRequest,
) -> Result<(Found, Option<Ending>), Stop> {
    request
        .run(m, prog, started, limits, progress)?
        .ok_or_else(|| Stop::Fault("full search stopped at Init".into()))
}

impl TraceRequest {
    pub(crate) fn run<'a, F: FnMut(Progress)>(
        self,
        m: &Machine<'a>,
        prog: &'a Program,
        started: Started<'a>,
        limits: Limits,
        progress: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F,
    ) -> Result<Option<(Found, Option<Ending>)>, Stop> {
        let finalizing = self.finalizing;
        let (dfid, boundary) = match self.input {
            SearchInput::Full => (None, false),
            SearchInput::Dfid(n) => (
                Some(warpspec_abi::dfid::Traversal::new(n.get().into())),
                false,
            ),
            SearchInput::InitialOnly => (None, true),
            SearchInput::Compiled(claim) => {
                let (dispatch, seconds) = (claim.claim.dispatch(), claim.claim.seconds());
                let run = Run {
                    evidence: Claimed::new(claim),
                    dfid: None,
                    finalizing,
                    explore: |s: &mut Search<'_, '_, Claimed>,
                              publish: &mut dyn FnMut(Progress)| {
                        s.verify(publish).map(Some)
                    },
                };
                let Some((mut found, ending)) = explored(m, prog, started, limits, progress, run)?
                else {
                    return Err(stop(mismatch()));
                };
                // replaying the witness is no part of the search that found it
                found.1.dispatch = dispatch;
                found.1.seconds = seconds;
                return Ok(Some((found, ending)));
            }
        };
        // the interpreter cannot merge a continued violation list and a temporal verdict, where
        // binding a claim's temporal witness has already excluded earlier violations
        if prog.continue_search.is_some() && started.plan.is_some() {
            return Err(Stop::Unsupported(
            "--continue does not check temporal liveness PROPERTIES; rerun with --skip-liveness"
                .into(),
        ));
        }
        let run = Run {
            evidence: Live,
            dfid,
            finalizing,
            explore: |s: &mut Search<'_, '_, Live>, publish: &mut dyn FnMut(Progress)| {
                if boundary {
                    s.initial_only(publish)
                } else {
                    s.search(publish).map(Some)
                }
                .map(|answer| answer.map(Explored::from))
            },
        };
        explored(m, prog, started, limits, progress, run)
    }
}

/// What one run of the search confirms and how it goes about it
struct Run<E, X> {
    evidence: E,
    dfid: Option<warpspec_abi::dfid::Traversal<()>>,
    finalizing: Option<Finalizing>,
    explore: X,
}

/// How exploring the states ended
pub(super) enum Explored {
    /// With this verdict and the trace to it
    Ended(Verdict, Option<Trace>),
    /// With a claimed lasso, which leaves nothing else to check
    Lasso(Verdict, LassoShown),
}

/// How far TLC's liveness printer has shown a claimed lasso
pub(super) enum LassoShown {
    /// Not yet: recovering these states again shows nothing
    Unprinted(LassoStates),
    /// It recovered each state again, and finalized the run where the run has finalizers
    Recovered(Option<Finalized>),
}

impl From<(Verdict, Option<Trace>)> for Explored {
    fn from((verdict, trace): (Verdict, Option<Trace>)) -> Self {
        Explored::Ended(verdict, trace)
    }
}

/// [`run_started`] with the search and what it confirms decided by `run`
fn explored<'a, E: Evidence, F: FnMut(Progress)>(
    m: &Machine<'a>,
    prog: &'a Program,
    started: Started<'a>,
    limits: Limits,
    progress: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F,
    run: Run<
        E,
        impl FnOnce(&mut Search<'_, 'a, E>, &mut dyn FnMut(Progress)) -> R<Option<Explored>>,
    >,
) -> Result<Option<(Found, Option<Ending>)>, Stop> {
    let Run {
        evidence,
        dfid,
        finalizing,
        explore,
    } = run;
    let Started {
        init,
        props,
        plan,
        exec,
        under_symmetry,
        perms,
    } = started;
    let searching = Instant::now();
    m.scope_predicate_closures(&props);
    let live = match plan {
        None => None,
        Some(p) => {
            let reductions = warpspec_abi::check_order::Reductions {
                view: prog.plan.view.is_some(),
                permutes: !perms.is_empty(),
            };
            TemporalGraph::select(prog.cycle_search, reductions)
                .map_err(|why| Stop::Unsupported(why.to_string()))?;
            let nodes = match (reductions.permutes, reductions.view) {
                (_, true) => Nodes::Views,
                (true, false) => Nodes::Orbits,
                (false, false) => Nodes::States,
            };
            Some(Recorder::new(p, nodes, &exec))
        }
    };
    let cont = prog.continue_search.map(crate::diag::ContinueTracker::new);
    let follows = live.as_ref().map_or(LiveSteps::None, |g| g.plan.steps());
    // a graph of orbits may give up, and its effects let it where they are not observable
    let numbered = live
        .as_ref()
        .filter(|g| g.orbits() && !exec.temporal.observable())
        .map(|g| &g.plan);
    let graph = match evidence.feeds_graph().map_err(stop)? {
        true => crate::diag::Graph::new(m, follows, numbered).map_err(stop)?,
        false => None,
    };
    // what TLC computes once at startup is done; what follows it computes for each state
    m.enter_stage(crate::eval::Stage::Search);
    m.search.distinct.set(Some(0));
    let mut s = Search {
        init_rng: m.rng_state(),
        m,
        prog,
        props: &props,
        init,
        nodes: BudgetedVec::new(),
        seen: Seen::default(),
        pool: Pool::default(),
        perms,
        stats: SearchTotals::default(),
        limits: limits.clone(),
        limit: None,
        full: false,
        past_slots: false,
        since_measured: 0,
        unprinted: None,
        live,
        unrecorded: None,
        exec: exec.clone(),
        checks: Checks::All,
        graph,
        cont,
        finalizing,
        prefix: None,
        interrupted: Cell::new(None),
        evidence,
        dfid,
        row: None,
    };
    let workers = if s.parallel() { prog.workers } else { 1 };
    if !E::LIVE {
        m.set_effects(Effects::Rehearsed);
    }
    let mut publish = progress(&m.output.prints.log(), under_symmetry.as_ref());
    let r = explore(&mut s, &mut publish);
    if E::LIVE {
        s.stats.workers(workers, m.search.dispatch.get());
    }
    // a full table stops the search as the compiled checker's does, which keeps what it
    // printed before then
    if s.full {
        if !E::LIVE {
            return Err(stop(mismatch()));
        }
        return Err(Stop::TableFull(m.output.prints.take()));
    }
    // `run` reports a stop short of the memory the search may hold
    if let Some(why) = s.limit.take() {
        return Err(Stop::Limit(why));
    }
    let Some(answer) = r.map_err(stop)? else {
        return Ok(None);
    };
    let (mut verdict, mut trace) = match answer {
        Explored::Ended(verdict, trace) => (verdict, trace),
        Explored::Lasso(verdict, shown) => {
            if let LassoShown::Unprinted(states) = &shown {
                s.regenerate(states.recovered()).map_err(stop)?;
            }
            let stats = s.stats.finish(searching.elapsed().as_secs_f64());
            let ending = match shown {
                LassoShown::Unprinted(states) => s.finalizing.map(|_| Ending::Lasso(states)),
                LassoShown::Recovered(finalized) => finalized.map(Ending::Failure),
            };
            return Ok(Some((
                (verdict, stats, None, under_symmetry, None, None),
                ending,
            )));
        }
    };
    name_action(m, prog, &verdict, trace.as_ref());
    if m.search.queue.get() == crate::eval::Queue::Finished
        && (s.live.is_some() || matches!(s.unrecorded, Some(Unrecorded::Symmetry { .. })))
    {
        return Err(Stop::Unsupported(
            "liveness on a graph stopped by TLCSet before the next dequeue".into(),
        ));
    }
    let (cov_report, dump_report) = match s.graph.take() {
        Some(graph) => graph.finish(m, s.stats.generated).map_err(stop)?,
        None => (None, None),
    };
    // the temporal properties are checked once the search found every state, and nothing
    // else, as TLC checks them
    let finalizing = s.finalizing.take();
    let mut ending = finalizing
        .as_ref()
        .map(|f| match f.done.borrow_mut().take() {
            Some(done) => Ending::Failure(done.finalized),
            None => Ending::NoTrace {
                initial: s.stats.init.map_or(s.stats.generated, |i| i.generated),
            },
        });
    if let (Verdict::Passed, Some(g)) = (&verdict, &s.live)
        && !g.orbits()
    {
        let rp = ViewReplay::new(&s);
        if let Some(found) = live::check_finished(m, g, Some(&rp), &s.exec).map_err(stop)? {
            // TLC's liveness printer recovers the lasso between its ALIAS rows, so it is
            // finalized here, while the search that replays it is still held
            let finalizers = finalizing.as_ref().map(|f| &f.finalizers);
            if !found.replays() {
                s.regenerate(found.states.recovered()).map_err(stop)?;
            }
            let (properties, finalized) = found
                .print(m, g.walked(), &rp, finalizers, s.stop_counts())
                .map_err(stop)?;
            let lasso = found.lasso;
            verdict = Verdict::LivenessViolated { properties, lasso };
            ending = finalized.map(Ending::Failure);
        }
    }
    E::finish(&s, &verdict).map_err(stop)?;
    let (unreduced, undecided) = match s.unrecorded.take() {
        Some(Unrecorded::Symmetry { plan, why }) => (Some(*plan), Some(why)),
        Some(Unrecorded::Claimed(_)) => (None, None),
        None => {
            let plan = (s.live.take().filter(Recorder::orbits)).map(|g| g.plan);
            let plan = match prog.cycle_search {
                CycleSearch::Run => plan,
                // the search passed the safety parts of the temporal PROPERTIES on one state of
                // each orbit alone
                CycleSearch::Skip => plan.filter(live::Plan::has_safety_part),
            };
            (plan, None)
        }
    };
    let stats = std::mem::take(&mut s.stats);
    drop(s);
    if let (Verdict::Passed, Some(plan)) = (&verdict, unreduced)
        && let Some(found) = unreduced_liveness(m, &props, init, plan, exec, limits)?
    {
        match found {
            Unreduced::Lasso(properties, lasso, states) => {
                verdict = Verdict::LivenessViolated { properties, lasso };
                ending = ending.map(|_| Ending::Lasso(states));
            }
            Unreduced::Prefix(violated, shown, path) => {
                (verdict, trace) = (violated, shown);
                name_action(m, prog, &verdict, trace.as_ref());
                ending = ending.map(|_| Ending::Prefix(path));
            }
            Unreduced::Raised(raised, path, finalized) => {
                let unfinalized = ending.is_some() && finalized.is_none();
                if let Some(why) = raised_beside(undecided, unfinalized) {
                    return Err(Stop::Unsupported(format!(
                        "under the SYMMETRY, the search over every state for the temporal \
                         PROPERTIES met an error on a state the search by orbits did not stand \
                         for, {why}"
                    )));
                }
                name_action(m, prog, &raised, path.as_ref());
                (verdict, trace) = (raised, path);
                ending = finalized.map(Ending::Failure);
            }
        }
    }
    let stats = stats.finish(searching.elapsed().as_secs_f64());
    Ok(Some((
        (
            verdict,
            stats,
            trace,
            under_symmetry,
            cov_report,
            dump_report,
        ),
        ending,
    )))
}

/// Notes where the actions of the counterexample are defined, for the lines that name them
fn name_action<'p>(m: &Machine<'p>, prog: &Program, verdict: &Verdict, trace: Option<&Trace>) {
    if prog.plan.alias.is_some()
        && let Some(actions) = m.actions.get()
    {
        m.name_actions(actions);
    } else if (matches!(
        trace.and_then(Trace::failure),
        Some(TraceFailure::Liveness | TraceFailure::EvalError(_))
    ) || matches!(
        verdict,
        Verdict::PropertyViolated {
            kind: PropertyKind::SafetyTemporal,
            ..
        }
    )) && let Some([action]) = prog.spec_info.actions.as_deref()
    {
        m.output
            .messages
            .borrow_mut()
            .diagnostic_actions
            .insert(action.name.clone(), Some(action.loc.location()));
    }
}

/// Why an error the search over every state raised leaves the check with no answer: TLC's search
/// by orbits may have met it first, or what runs after the search reads its counts
fn raised_beside(undecided: Option<String>, unfinalized: bool) -> Option<String> {
    if let Some(why) = undecided {
        return Some(format!("and TLC's search by orbits is undecided: {why}"));
    }
    unfinalized.then(|| "which a POSTCONDITION or an ALIAS would finalize".to_owned())
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// Whether workers may expand this search's states, as `Limits` and the spec allow
    pub(super) fn parallel(&self) -> bool {
        E::LIVE
            && !self.deepens()
            && self.graph.is_none()
            && self.cont.is_none()
            && par::can_parallelize(self.m, &self.limits, self.live.as_ref())
    }

    /// Whether the search ran past its time limit, or was given up
    pub(super) fn out_of_time(&self) -> bool {
        self.limits
            .max_elapsed
            .is_some_and(|d| self.m.began.elapsed() > d)
            || self.limits.cancel.as_ref().is_some_and(Cancel::cancelled)
    }

    /// Whether TLC checks a state for a deadlock once the error expanding it returns: with
    /// deadlock checking, where Next generated none of its `count` successors before the
    /// error (`Worker.run` compares `statesGenerated` after `doNextFailed`). An incomplete
    /// successor or a constraint's error comes after TLC generated the successor
    pub(super) fn raised_first(&self, count: u64, cause: NextCause) -> bool {
        count == 0
            && self.prog.check_deadlock
            && self.checks == Checks::All
            && cause.pruner().is_none()
            && cause != NextCause::Incomplete
    }

    /// Stops the search past its time limit or once its caller gave it up
    pub(super) fn within_time(&mut self) -> R<()> {
        if !self.out_of_time() {
            return Ok(());
        }
        let why = self.limits.passed();
        self.limit = Some(why.clone());
        Err(Fault::Unsupported(why))
    }

    /// Whether a limit or the memory gate stopped the search, so no count it reached is TLC's
    pub(super) fn stopped_short(&self) -> bool {
        self.limit.is_some() || self.m.limits.memory.stopped().is_some()
    }

    /// Stops the search past its limits
    pub(super) fn within_limits(&mut self) -> R<()> {
        let why = match self.limits.max_distinct {
            Some(n) if self.stats.distinct > n => format!("more than {n} distinct states"),
            _ if self.out_of_time() => self.limits.passed(),
            _ => return Ok(()),
        };
        self.limit = Some(why.clone());
        Err(Fault::Unsupported(why))
    }

    /// The search, its counts left where it stopped
    pub(super) fn search(
        &mut self,
        progress: &mut dyn FnMut(Progress),
    ) -> R<(Verdict, Option<Trace>)> {
        let r = if self.dfid.is_some() {
            self.initial_then(progress, Self::deepen)
        } else {
            self.levels(progress)
        };
        // an initial invariant violation has no totals and keeps depth zero, as
        // the compiled pipeline reports it
        let at_init = matches!(&r, Ok((Verdict::Violated { .. }, Some(t)))
            if t.failure() == Some(TraceFailure::Invariant(InvariantSite::InitialState)));
        self.stats
            .close_depth(if at_init { 0 } else { self.depth() });
        r
    }

    pub(super) fn counts(&self, depth: u64, queue: u64, workers: u32) -> Progress {
        Progress {
            depth,
            generated: self.stats.generated,
            distinct: self.stats.distinct,
            queue,
            workers,
        }
    }
}
