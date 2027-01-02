//! The claim bound to the started interpreter, and each fact of it a run confirms

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_abi::RaisedKind;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::graph::GraphLog;
use warpspec_abi::wire::{ProposedPrints, claim};

use crate::action::init_may_reject;
use crate::diag::LiveSteps;
use crate::error::{Fault, R};
use crate::eval::{Deferral, Machine, St};
use crate::fingerprint::State;
use crate::list::List;
use crate::live::Plan;
use crate::par;
use crate::startup::{Invariant, Ordinal, ResolvedChecks, Started};
use crate::value::{Budget, Value};

use crate::check::dfid;
use crate::check::failure::recovery;
use crate::check::judge::first_invariant;
use crate::check::report::{InitCount, Stats};
use crate::check::search::Search;
use crate::check::verdict::{CheckRaised, Verdict};
use crate::check::witness::claimed::Claimed;
use crate::check::witness::cursor::{ContinueCursor, Cursor};
use crate::check::witness::steps::{self, LastStep, Logged};
use crate::check::witness::words::{StateWords, replay_matches};
use crate::check::witness::{RowStanding, WitnessMismatch, check};

pub(crate) struct Lookups {
    pub done: SearchedEffects,
    pub seen: SeenInput,
}

/// What the claimed search did to TLC's shared state
#[derive(Default)]
pub(crate) struct SearchedEffects {
    /// The registers it left, where a finalizer of the run may read one
    pub registers: Option<HashMap<crate::eval::Register, Value>>,
    /// The registers as Init left them, none where it stopped in Init
    pub after_init: Option<HashMap<crate::eval::Register, Value>>,
    /// What it printed, which accepting its claim prints
    pub prints: ProposedPrints,
    pub rows: ClaimedRows,
}

/// What the rows of the claim's path started from ([`warpspec_abi::wire::PathRows`])
#[derive(Default)]
pub(crate) enum ClaimedRows {
    #[default]
    Unsaid,
    Alike,
    Each(Vec<ClaimedRow>),
}

/// The registers a row of the claimed search started from
pub(crate) struct ClaimedRow {
    pub registers: HashMap<crate::eval::Register, Value>,
    /// The kept successors, in ascending order, whose invariants TLC checks before it comes to
    /// the path's own
    pub earlier: Vec<u64>,
}

pub(crate) enum SeenInput {
    Supplied(HashSet<Vec<Value>>),
    Unused,
}

impl Lookups {
    /// A supplied pass set cannot contain a state that fails a state-only invariant
    pub(crate) fn check_pass<'p>(&self, m: &Machine<'p>, props: &ResolvedChecks<'p>) -> R<()> {
        let SeenInput::Supplied(states) = &self.seen else {
            return Ok(());
        };
        if props.invariants.is_empty() || par::inv_uses_level(m.prog) || par::search_uses_impure(m)
        {
            return Ok(());
        }
        let _deferred = m.defer_as(Deferral::Verification);
        states.iter().try_for_each(|state| {
            if let Some((index, _)) = first_invariant(m, props, St::Full(state))? {
                return Err(WitnessMismatch::PassStateViolatesInvariant {
                    invariant: props.invariants[index].name.clone(),
                }
                .into_fault());
            }
            Ok(())
        })
    }

    pub(super) fn verify(self, s: &Search<'_, '_, Claimed>) -> R<()> {
        if let Some(regs) = &self.done.registers {
            check(*regs == *s.m.registers.values.borrow(), || {
                WitnessMismatch::RegistersMismatch
            })?;
        }
        if let SeenInput::Supplied(seen) = self.seen {
            check(seen.len() as u64 == s.stats.distinct, || {
                WitnessMismatch::SeenStatesMismatch {
                    claimed: seen.len(),
                    actual: s.stats.distinct,
                }
            })?;
            check(
                s.nodes.iter().all(|n| seen.contains(n.state.as_ref())),
                || WitnessMismatch::SeenStateMissing,
            )?;
            *s.m.seen_states.borrow_mut() = seen;
        }
        if let Some(left) = s.m.output.proposed.take() {
            return check(left.len() == 0, || WitnessMismatch::UnmadePrints {
                count: left.len(),
            });
        }
        // only a search that failed in Init printed nothing after it
        let init = matches!(s.evidence.0.terminal()?, Terminal::Init(_));
        let prints = if init {
            self.done.prints
        } else {
            self.done.prints.past_init()
        };
        let _accepted = s.m.run_effects();
        s.m.print_proposed(prints)
    }
}

/// Whether a stopped claim carries a complete history or a lineage stop path
#[derive(Clone, Copy)]
pub(in crate::check) enum ExpansionSource<'a> {
    History(&'a claim::History),
    StopPath(&'a claim::StopPath),
}

impl<'a> ExpansionSource<'a> {
    pub(in crate::check) fn last_row(self) -> R<&'a claim::Expansion> {
        match self {
            Self::History(h) => h
                .rows
                .last()
                .ok_or_else(|| WitnessMismatch::EmptyExpansionHistory.into_fault()),
            Self::StopPath(sp) => Ok(&sp.last),
        }
    }
}

/// The terminal event, independent of whether earlier violations were enabled
pub(in crate::check) enum Terminal<'a> {
    Pass(Option<&'a claim::History>),
    Init(&'a claim::InitExit),
    Expansion {
        source: ExpansionSource<'a>,
        failure: &'a claim::ExpansionFault,
        step: &'a Option<claim::StoppedStep>,
    },
    TemporalNext {
        source: ExpansionSource<'a>,
        raised: &'a claim::RaisedStep,
    },
    SafetyTemporal {
        source: ExpansionSource<'a>,
        property: &'a claim::Check,
        path: &'a claim::Path,
    },
    Cycle {
        source: ExpansionSource<'a>,
        lasso: &'a claim::Lasso,
        status: claim::TemporalStatus,
    },
}

impl<'a> Terminal<'a> {
    pub(in crate::check) fn of(exit: &'a claim::SearchExit) -> R<Self> {
        use claim::{BfsExit, ContinueExit, DfidExit, FatalEvent, FinishedCounts, SearchExit};
        match exit {
            SearchExit::Dfid(DfidExit::Finished { .. })
            | SearchExit::Bfs(BfsExit::Finished { .. }) => Ok(Self::Pass(None)),
            SearchExit::Dfid(DfidExit::InitFailure(e))
            | SearchExit::Bfs(BfsExit::InitFailure(e)) => Ok(Self::Init(e)),
            SearchExit::Dfid(DfidExit::ExpansionFailure(e))
            | SearchExit::Bfs(BfsExit::ExpansionFailure(e)) => Ok(Self::Expansion {
                source: ExpansionSource::History(&e.history),
                failure: &e.failure,
                step: &e.step,
            }),
            SearchExit::Bfs(BfsExit::ExpansionStop(e)) => Ok(Self::Expansion {
                source: ExpansionSource::StopPath(&e.path),
                failure: &e.failure,
                step: &e.step,
            }),
            SearchExit::Bfs(BfsExit::TemporalNext(e)) => Ok(Self::TemporalNext {
                source: ExpansionSource::History(&e.history),
                raised: &e.raised,
            }),
            SearchExit::Bfs(BfsExit::TemporalNextStop(e)) => Ok(Self::TemporalNext {
                source: ExpansionSource::StopPath(&e.path),
                raised: &e.raised,
            }),
            SearchExit::Bfs(BfsExit::SafetyTemporal(e)) => Ok(Self::SafetyTemporal {
                source: ExpansionSource::History(&e.history),
                property: &e.property,
                path: &e.path,
            }),
            SearchExit::Bfs(BfsExit::SafetyTemporalStop(e)) => Ok(Self::SafetyTemporal {
                source: ExpansionSource::StopPath(&e.stop),
                property: &e.property,
                path: &e.path,
            }),
            SearchExit::Bfs(BfsExit::Lasso(e)) => Ok(Self::Cycle {
                source: ExpansionSource::History(&e.history),
                lasso: &e.lasso,
                status: e.status.clone(),
            }),
            SearchExit::Bfs(BfsExit::LassoStop(e)) => Ok(Self::Cycle {
                source: ExpansionSource::StopPath(&e.stop),
                lasso: &e.lasso,
                status: e.status.clone(),
            }),
            SearchExit::Continue(ContinueExit::Finished {
                counts: FinishedCounts::Recorded(h),
                ..
            }) => Ok(Self::Pass(Some(h))),
            SearchExit::Continue(ContinueExit::Interrupted { terminal, .. }) => {
                match terminal.as_ref() {
                    FatalEvent::Init(e) => Ok(Self::Init(e)),
                    FatalEvent::Expansion(e) => Ok(Self::Expansion {
                        source: ExpansionSource::History(&e.history),
                        failure: &e.failure,
                        step: &e.step,
                    }),
                    FatalEvent::TemporalNext(e) => Ok(Self::TemporalNext {
                        source: ExpansionSource::History(&e.history),
                        raised: &e.raised,
                    }),
                    FatalEvent::SafetyTemporal(e) => Ok(Self::SafetyTemporal {
                        source: ExpansionSource::History(&e.history),
                        property: &e.property,
                        path: &e.path,
                    }),
                    FatalEvent::Lasso(e) => Ok(Self::Cycle {
                        source: ExpansionSource::History(&e.history),
                        lasso: &e.lasso,
                        status: e.status.clone(),
                    }),
                }
            }
            _ => Err(WitnessMismatch::UnsupportedSearchExit.into_fault()),
        }
    }
}

/// A run's coverage and its state dump, each where it was asked for
pub(crate) type GraphReports = (
    Option<crate::diag::CoverageReport>,
    Option<crate::diag::DumpReport>,
);

/// A successor past the one the search stopped at which repeats a state it does not name, by its
/// place among the successors, in the words of the claim
type LaterRepeat = (u64, Vec<u64>);

/// Where the coverage and the state dump of a claimed search come from
pub(crate) enum GraphEvidence {
    /// The search stopped in Init, or the run searches itself ([`BoundEvidence::Searched`]), so
    /// the confirming run records the graph
    /// ([`Evidence::feeds_graph`](crate::check::witness::Evidence::feeds_graph))
    Repeated,
    /// The log of its steps, which has to add up to `totals` and to end as `last` says
    Logged {
        totals: ClosingTotals,
        last: LastStep,
        /// The search stopped at a successor TLC has no fingerprint of
        unkeyed: bool,
        later: Vec<LaterRepeat>,
    },
    /// Read from that log, whose Init generated as many states. What the replay of the error
    /// the search stopped at writes again is still to come
    Read(Box<crate::diag::Graph>, u64),
}

/// The states a dump writes of a compiled search, which keeps the members of a set alone
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DumpedSets {
    /// Every set is listed
    Listed,
    /// A set TLC may print otherwise, such as `1..3`, leaves the dump unwritten
    AsTlc,
}

/// Whether a run has the coverage and the dump it asks for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum GraphWritten {
    Yes,
    /// How TLC prints a set of a state is unknown, under [`DumpedSets::AsTlc`]
    SetNotation,
}

impl GraphEvidence {
    pub(crate) fn of(claim: &claim::ExitClaim) -> R<Self> {
        let terminal = Terminal::of(claim.outcome())?;
        let unkeyed = matches!(
            terminal,
            Terminal::Expansion {
                failure: claim::ExpansionFault::Fingerprint { .. },
                ..
            }
        );
        let last = match terminal {
            Terminal::Init(_) => return Ok(Self::Repeated),
            Terminal::Expansion { step, .. } => match step {
                Some(claim::StoppedStep::Passed | claim::StoppedStep::Violated { .. }) => {
                    LastStep::Stopped { raised: false }
                }
                Some(claim::StoppedStep::Raised(_)) => LastStep::Stopped { raised: true },
                None => LastStep::Unknown,
            },
            // TLC's liveness step follows a whole row, so the row it stops on counts in full
            Terminal::TemporalNext { .. } => LastStep::Raised,
            Terminal::Pass(_) | Terminal::SafetyTemporal { .. } | Terminal::Cycle { .. } => {
                LastStep::Whole
            }
        };
        Ok(Self::Logged {
            totals: claim.unverified_totals(),
            last,
            unkeyed,
            later: Self::unnamed(claim)?,
        })
    }

    /// The successors a replay of the error the search stopped at goes on to, whose states the
    /// claim leaves unnamed
    fn unnamed(claim: &claim::ExitClaim) -> R<Vec<LaterRepeat>> {
        use claim::{ExpansionFault, Standing, SuccessorCheck};
        let Terminal::Expansion {
            source,
            failure: ExpansionFault::Check(SuccessorCheck::Unclassified { later, .. }),
            ..
        } = Terminal::of(claim.outcome())?
        else {
            return Ok(Vec::new());
        };
        let first = source.last_row()?.emissions.len() as u64;
        let repeats = (first..).zip(later).filter_map(|(at, t)| match t.standing {
            Standing::Visited {} => Some((at, t.state.clone())),
            Standing::Repeats { .. } | Standing::New {} | Standing::Pruned {} => None,
        });
        Ok(repeats.collect())
    }

    /// Writes what the run that `started` asked for from the `log` of the search, in states of
    /// `words` words that `decode` reads
    pub(crate) fn write<'p>(
        &mut self,
        m: &Machine<'p>,
        started: &Started<'p>,
        log: &GraphLog,
        words: usize,
        decode: impl Fn(&[u64]) -> R<Vec<Value>>,
    ) -> R<()> {
        let Self::Logged {
            totals,
            last,
            unkeyed,
            ref later,
        } = *self
        else {
            return Ok(());
        };
        let plan = started.plan.as_ref();
        let follows = plan.map_or(LiveSteps::None, Plan::steps);
        let Some(mut graph) = crate::diag::Graph::new(m, follows, None)? else {
            return Ok(());
        };
        let initial = match totals {
            ClosingTotals::Bfs(t) => t.initial,
            ClosingTotals::Dfid(_) | ClosingTotals::Unavailable => 0,
        };
        let logged = graph.replay(m, log, words, initial, &decode)?;
        let stopped = match last {
            LastStep::Whole | LastStep::Raised => false,
            LastStep::Stopped { .. } | LastStep::Unknown => true,
        };
        check(logged.matches(totals, stopped, unkeyed), || {
            WitnessMismatch::GraphTotalsMismatch { logged, totals }
        })?;
        let keyed = m.prog.plan.view.is_some() || !started.perms.is_empty();
        if m.prog.draws_graph() && keyed && !later.is_empty() {
            let decode = &decode;
            let logged = Logged { log, words, decode };
            let states = (later.iter())
                .map(|(_, words)| Ok(List::from(decode(words)?)))
                .collect::<R<Vec<_>>>()?;
            let (perms, level) = (&started.perms, graph.reached());
            let found = m.unobserved(|| steps::reached(m, perms, &logged, &states, level))?;
            for ((at, _), id) in later.iter().zip(found) {
                let id = id.ok_or_else(|| {
                    Fault::Internal("the log of a state graph lacks a repeated state".into())
                })?;
                for state in logged.numbered(m, &[id])? {
                    graph.stands(m, *at, &state)?;
                }
            }
        }
        if m.prog.coverage && init_may_reject(m.prog, started.init) {
            steps::rejected(m, started.init)?;
        }
        if let Some(plan) = plan.filter(|_| m.prog.coverage) {
            let decode = &decode;
            steps::count(
                m,
                plan,
                &started.perms,
                &Logged { log, words, decode },
                last,
            )?;
        }
        *self = Self::Read(Box::new(graph), initial);
        Ok(())
    }

    /// The reports of the run `m` made once it has recovered any failure, None where the
    /// confirming run makes them
    pub(crate) fn reports(self, m: &Machine<'_>) -> R<Option<GraphReports>> {
        let prog = m.prog;
        match self {
            Self::Read(graph, initial) => graph.finish(m, initial).map(Some),
            Self::Repeated => Ok(None),
            Self::Logged { .. } if !prog.coverage && prog.dump.is_none() => Ok(Some((None, None))),
            Self::Logged { .. } => Err(Fault::Internal(
                "a compiled search that recorded no state graph".into(),
            )),
        }
    }
}

pub(crate) enum BoundEvidence {
    Passed {
        stats: super::claimed::ClaimTotals,
        initial: u64,
        lookups: Box<Lookups>,
    },
    Witness(Box<WireReplay>),
    /// The claim leaves out the states a SYMMETRY merges, so the run searches itself and has to
    /// find what was `claimed`
    Searched {
        dispatch: Option<claim::Dispatch>,
        claimed: ClaimedOrbits,
    },
}

/// What a claimed search by orbits says of the run's own
#[derive(Clone, Copy)]
pub(crate) enum ClaimedOrbits {
    /// A temporal predicate raised on a merged state
    Raised,
    /// It passed or not and closed with `totals`. TLC's liveness steps expand merged states
    /// again, which its coverage counts
    Covered { passed: bool, totals: ClosingTotals },
}

impl ClaimedOrbits {
    pub(crate) fn of(claim: &claim::ExitClaim, covers: bool) -> R<Option<Self>> {
        if let claim::SearchExit::Bfs(claim::BfsExit::OrbitsRaised(_)) = claim.outcome() {
            return Ok(Some(Self::Raised));
        }
        if !covers {
            return Ok(None);
        }
        Ok(Some(Self::Covered {
            passed: matches!(Terminal::of(claim.outcome())?, Terminal::Pass(_)),
            totals: claim.unverified_totals(),
        }))
    }

    pub(crate) fn confirmed(self, verdict: &Verdict, stats: &Stats) -> bool {
        match self {
            Self::Raised => !matches!(verdict, Verdict::Passed | Verdict::LivenessViolated { .. }),
            Self::Covered { passed, totals } => {
                let counted = match totals {
                    ClosingTotals::Bfs(t) => {
                        (t.generated, t.distinct) == (stats.generated, stats.distinct)
                    }
                    ClosingTotals::Dfid(_) | ClosingTotals::Unavailable => true,
                };
                passed == matches!(verdict, Verdict::Passed) && counted
            }
        }
    }
}

/// The candidate and the error have both matched before insertion
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum AdmissionFault {
    Constraint,
    View(RaisedKind),
    Fingerprint(RaisedKind),
}

/// Parent links were indexed on admission
pub(crate) struct WireReplay {
    pub(in crate::check) claim: Box<claim::ExitClaim>,
    pub(in crate::check) expected: Stats,
    pub(in crate::check) states: StateWords,
    /// What the claim looked up while the run still has to confirm the claim, `None` once it stands
    pending: RefCell<Option<Lookups>>,
    pub(in crate::check) continued: Option<ContinueCursor>,
    pub(in crate::check) emitted: usize,
    pub(super) cursor: Cursor,
    pub(super) admission_fault: Option<AdmissionFault>,
}

/// A claim whose execution contract matched before decoding any state
pub(crate) struct MatchedClaim(claim::ExitClaim);

impl MatchedClaim {
    pub(crate) fn admit(
        request: &claim::Request,
        model: Option<&dyn crate::PackedModel>,
        claim: claim::ExitClaim,
    ) -> Option<Self> {
        (claim.request() == request && model.is_none_or(|m| m.matches_slots(&claim)))
            .then_some(Self(claim))
    }

    pub(crate) fn claim(&self) -> &claim::ExitClaim {
        &self.0
    }
}

impl WireReplay {
    /// Every complete state `claim` carries that a replay reads, each once: the history's roots
    /// and emissions, Init's checked states, a lasso's nodes and arrival and a complete partial
    /// state
    pub(crate) fn claim_states(claim: &claim::ExitClaim) -> R<Vec<Vec<u64>>> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        let mut add = |words: &[u64]| {
            if seen.insert(words.to_vec()) {
                out.push(words.to_vec());
            }
        };
        let history = |h: &claim::History, add: &mut dyn FnMut(&[u64])| {
            for root in &h.roots {
                add(&root.state);
            }
            for row in &h.rows {
                for e in &row.emissions {
                    add(&e.candidate.state);
                }
            }
        };
        let stop_path = |sp: &claim::StopPath, add: &mut dyn FnMut(&[u64])| {
            add(&sp.root_state);
            for step in &sp.steps {
                add(&step.state);
            }
            for e in &sp.last.emissions {
                add(&e.candidate.state);
            }
        };
        let source_states = |src: ExpansionSource<'_>, add: &mut dyn FnMut(&[u64])| match src {
            ExpansionSource::History(h) => history(h, add),
            ExpansionSource::StopPath(sp) => stop_path(sp, add),
        };
        let walk = |path: &claim::Path, add: &mut dyn FnMut(&[u64])| {
            add(&path.initial.state);
            for step in &path.steps {
                add(&step.state);
            }
        };
        let partial = |p: &claim::PartialState, add: &mut dyn FnMut(&[u64])| {
            if let Some(words) = p.words.iter().copied().collect::<Option<Vec<u64>>>() {
                add(&words);
            }
        };
        match Terminal::of(claim.outcome())? {
            Terminal::Pass(None) => {}
            Terminal::Pass(Some(h)) => history(h, &mut add),
            Terminal::Init(i) => {
                for c in &i.checked {
                    add(&c.state);
                }
                if let claim::InitFault::Incomplete(p) = &i.failure {
                    partial(p, &mut add);
                }
            }
            Terminal::Expansion {
                source,
                failure,
                step,
            } => {
                source_states(source, &mut add);
                if let Some(claim::StoppedStep::Violated { path, .. }) = step {
                    walk(path, &mut add);
                }
                match failure {
                    claim::ExpansionFault::SuccessorUnassigned { state, .. } => {
                        state.iter().for_each(|state| partial(state, &mut add));
                    }
                    claim::ExpansionFault::Check(claim::SuccessorCheck::Unclassified {
                        later,
                        ..
                    }) => {
                        for next in later {
                            add(&next.state);
                            if let claim::Standing::Repeats { representative, .. } = &next.standing
                            {
                                add(representative);
                            }
                        }
                    }
                    claim::ExpansionFault::Deadlock
                    | claim::ExpansionFault::Next { .. }
                    | claim::ExpansionFault::Constraint { .. }
                    | claim::ExpansionFault::Fingerprint { .. }
                    | claim::ExpansionFault::Check(_) => {}
                }
            }
            Terminal::TemporalNext { source, .. } => source_states(source, &mut add),
            Terminal::SafetyTemporal { source, path, .. } => {
                source_states(source, &mut add);
                walk(path, &mut add);
            }
            Terminal::Cycle { source, lasso, .. } => {
                source_states(source, &mut add);
                for node in &lasso.nodes {
                    add(&node.state);
                }
                if let Some(views) = &lasso.views {
                    add(&views.arrival);
                }
            }
        }
        Ok(out)
    }

    pub(crate) fn bind(
        MatchedClaim(claim): MatchedClaim,
        states: StateWords,
        lookups: Lookups,
    ) -> R<BoundEvidence> {
        let (roots, widest_level) = claim.history_widths();
        let expected = match claim.unverified_totals() {
            ClosingTotals::Bfs(t) => Stats {
                init: Some(InitCount {
                    generated: t.initial,
                    distinct: roots,
                }),
                generated: t.generated,
                distinct: t.distinct,
                depth: t.diameter,
                queue: t.queue,
                widest_level,
                workers: None,
                dispatch: claim.dispatch(),
                seconds: claim.seconds(),
            },
            ClosingTotals::Dfid(t) => dfid::stats(&claim, t)?,
            ClosingTotals::Unavailable => {
                return Err(WitnessMismatch::ClosingTotalsUnavailable.into_fault());
            }
        };
        let mut w = Self {
            continued: matches!(claim.outcome(), claim::SearchExit::Continue(_))
                .then(ContinueCursor::default),
            claim: Box::new(claim),
            expected,
            states,
            pending: RefCell::new(None),
            emitted: 0,
            cursor: Cursor::default(),
            admission_fault: None,
        };
        let terminal = w.terminal()?;
        let history = match terminal {
            Terminal::Pass(h) => h,
            Terminal::Expansion {
                source: ExpansionSource::History(h),
                ..
            }
            | Terminal::TemporalNext {
                source: ExpansionSource::History(h),
                ..
            }
            | Terminal::SafetyTemporal {
                source: ExpansionSource::History(h),
                ..
            }
            | Terminal::Cycle {
                source: ExpansionSource::History(h),
                ..
            } => Some(h),
            Terminal::Init(_)
            | Terminal::Expansion {
                source: ExpansionSource::StopPath(_),
                ..
            }
            | Terminal::TemporalNext {
                source: ExpansionSource::StopPath(_),
                ..
            }
            | Terminal::SafetyTemporal {
                source: ExpansionSource::StopPath(_),
                ..
            }
            | Terminal::Cycle {
                source: ExpansionSource::StopPath(_),
                ..
            } => None,
        };
        if let SeenInput::Supplied(seen) = &lookups.seen {
            check(seen.len() as u64 == w.expected.distinct, || {
                WitnessMismatch::SuppliedSeenCount {
                    seen: seen.len(),
                    expected: w.expected.distinct,
                }
            })?;
            if let Some(h) = history {
                if h.complete() {
                    let discoveries = w.claim.discoveries().count();
                    check(discoveries == seen.len(), || {
                        WitnessMismatch::DiscoveryCountMismatch {
                            discoveries,
                            seen: seen.len(),
                        }
                    })?;
                }
                for (_, discovery) in w.claim.discoveries() {
                    let candidate = discovery
                        .candidate(h)
                        .ok_or_else(|| WitnessMismatch::MissingDiscoveryCandidate.into_fault())?;
                    check(seen.contains(&w.decode(&candidate.state)?), || {
                        WitnessMismatch::DiscoveryMissingFromSeen
                    })?;
                }
            }
        }
        if let Terminal::Pass(_) = terminal
            && w.continued.is_none()
        {
            if let ClosingTotals::Bfs(t) = w.claim.unverified_totals() {
                check(t.finished(), || WitnessMismatch::UnfinishedPassTotals)?;
            }
            return Ok(BoundEvidence::Passed {
                stats: w.totals(),
                initial: w
                    .expected
                    .init
                    .ok_or_else(|| WitnessMismatch::MissingInitialTotals.into_fault())?
                    .generated,
                lookups: Box::new(lookups),
            });
        }
        *w.pending.get_mut() = Some(lookups);
        Ok(BoundEvidence::Witness(Box::new(w)))
    }

    /// Checks what the claim looked up against the search `s` that confirmed the rest of it
    /// Has the run make a continued claim's lines as it confirms them, between what TLC prints
    /// recovering each trace
    pub(crate) fn confirm_prints(&self, m: &Machine<'_>) {
        if self.continued.is_some()
            && let Some(lookups) = self.pending.borrow_mut().as_mut()
        {
            m.confirm_prints(std::mem::take(&mut lookups.done.prints));
        }
    }

    pub(super) fn confirm_lookups(&self, s: &Search<'_, '_, Claimed>) -> R<()> {
        let lookups = self
            .pending
            .take()
            .ok_or_else(|| WitnessMismatch::LookupsAlreadyConfirmed.into_fault())?;
        lookups.verify(s)
    }

    /// What each of the path's `len` rows started from, which a path through rows whose
    /// registers depend on others cannot do without. None where they all start from the same
    pub(super) fn rows(&self, len: usize, written: bool) -> R<Option<Vec<ClaimedRow>>> {
        let mut pending = self.pending.borrow_mut();
        let rows = pending.as_mut().map(|l| std::mem::take(&mut l.done.rows));
        match rows {
            Some(ClaimedRows::Each(rows)) => {
                check(rows.len() == len, || WitnessMismatch::ClaimedRowCount {
                    expected: len,
                    actual: rows.len(),
                })?;
                Ok(Some(rows))
            }
            Some(ClaimedRows::Alike) => Ok(None),
            Some(ClaimedRows::Unsaid) | None if written => Err(Fault::unsupported(
                "a counterexample through states that read TLC registers other states wrote",
            )),
            Some(ClaimedRows::Unsaid) | None => Ok(None),
        }
    }

    /// Refuses a path whose rows started from registers the claim does not give
    pub(super) fn same_registers(&self, written: bool) -> R<()> {
        match written {
            true => Err(Fault::unsupported(
                "a temporal counterexample of a search that writes TLC registers",
            )),
            false => Ok(()),
        }
    }

    /// Whether a run confirmed every fact of the claim
    pub(super) fn stands(&self) -> bool {
        self.pending.borrow().is_none()
    }

    pub(in crate::check) fn terminal(&self) -> R<Terminal<'_>> {
        Terminal::of(self.claim.outcome())
    }

    pub(super) fn decode(&self, words: &[u64]) -> R<Vec<Value>> {
        self.states.decode(words)
    }

    pub(in crate::check) fn history(&self) -> R<&claim::History> {
        match self.terminal()? {
            Terminal::Pass(Some(h)) => Ok(h),
            Terminal::Expansion {
                source: ExpansionSource::History(h),
                ..
            }
            | Terminal::TemporalNext {
                source: ExpansionSource::History(h),
                ..
            } => Ok(h),
            Terminal::Pass(None)
            | Terminal::Init(_)
            | Terminal::Expansion {
                source: ExpansionSource::StopPath(_),
                ..
            }
            | Terminal::TemporalNext {
                source: ExpansionSource::StopPath(_),
                ..
            }
            | Terminal::SafetyTemporal { .. }
            | Terminal::Cycle { .. } => Err(WitnessMismatch::HistoryUnavailable.into_fault()),
        }
    }

    /// The source of a search that stopped expanding the parent of its last row, whose
    /// discovery chain the witness follows before it runs that row again
    pub(super) fn stopped_source(&self) -> R<ExpansionSource<'_>> {
        match self.terminal()? {
            Terminal::Expansion { source, .. } | Terminal::TemporalNext { source, .. } => {
                Ok(source)
            }
            Terminal::Pass(_)
            | Terminal::Init(_)
            | Terminal::SafetyTemporal { .. }
            | Terminal::Cycle { .. } => Err(WitnessMismatch::NotStoppedExpansion.into_fault()),
        }
    }

    /// The last expansion row of a stopped search
    pub(super) fn last_row(&self) -> R<&claim::Expansion> {
        self.stopped_source()?.last_row()
    }

    pub(in crate::check) fn events(&self) -> R<&[claim::Event]> {
        use claim::{ContinueExit, SearchExit::Continue};
        match self.claim.outcome() {
            Continue(ContinueExit::Finished { violations, .. }) => Ok(violations),
            Continue(ContinueExit::Interrupted { earlier, .. }) => Ok(earlier),
            _ => Err(WitnessMismatch::ContinueEventsUnavailable.into_fault()),
        }
    }

    pub(in crate::check) fn violation(&mut self, index: Ordinal<Invariant>, name: &str) -> R<()> {
        use claim::{Event, InitialCheck, Predicate, SuccessorCheck};
        let c = self
            .continued
            .as_ref()
            .ok_or_else(|| WitnessMismatch::UnexpectedContinuedViolation.into_fault())?;
        let at = self
            .emitted
            .checked_sub(1)
            .ok_or_else(|| WitnessMismatch::ViolationBeforeEmission.into_fault())?
            as u64;
        let which = match self.events()?.get(c.events) {
            Some(Event::Initial {
                ordinal,
                failure:
                    InitialCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) if c.rows == 0 && *ordinal == at => which,
            Some(Event::Successor {
                row,
                emission,
                failure:
                    SuccessorCheck::Invariant {
                        which,
                        predicate: Predicate::Violated {},
                        ..
                    },
            }) if row.checked_add(1) == Some(c.rows as u64) && *emission == at => which,
            _ => {
                return Err(WitnessMismatch::ContinuedViolationPosition {
                    row: c.rows,
                    emission: at,
                    event: c.events,
                }
                .into_fault());
            }
        };
        check(
            which.index as usize == index.number() && which.name.as_str() == name,
            || WitnessMismatch::ContinuedViolationCheck {
                expected_index: which.index as usize,
                expected_name: which.name.as_str().to_owned(),
                actual_index: index.number(),
                actual_name: name.to_owned(),
            },
        )?;
        self.continued
            .as_mut()
            .ok_or_else(|| WitnessMismatch::UnexpectedContinuedViolation.into_fault())?
            .events += 1;
        Ok(())
    }

    pub(super) fn row_len(&self, rows: usize) -> R<usize> {
        let h = self.history()?;
        Ok(if rows == 0 {
            h.roots.len()
        } else {
            h.rows
                .get(rows - 1)
                .ok_or_else(|| {
                    WitnessMismatch::MissingHistoryRow {
                        row: rows - 1,
                        total_rows: h.rows.len(),
                    }
                    .into_fault()
                })?
                .emissions
                .len()
        })
    }

    pub(in crate::check) fn begin_row(&mut self, parent: u32) -> R<()> {
        let Some(c) = &self.continued else {
            return Ok(());
        };
        let row = c.rows;
        let expected_len = self.row_len(row)?;
        check(self.emitted == expected_len, || {
            WitnessMismatch::RowEmissionCount {
                row,
                expected: expected_len,
                actual: self.emitted,
            }
        })?;
        let expected_parent = self.history()?.rows.get(row).map(|r| r.parent);
        check(expected_parent == Some(u64::from(parent)), || {
            WitnessMismatch::RowParent {
                row,
                expected: expected_parent,
                actual: u64::from(parent),
            }
        })?;
        self.continued
            .as_mut()
            .ok_or_else(|| WitnessMismatch::UnexpectedContinuedViolation.into_fault())?
            .rows += 1;
        self.emitted = 0;
        self.cursor = Cursor::default();
        Ok(())
    }

    pub(in crate::check) fn prior(&self) -> R<Option<(u64, List<Value>)>> {
        let source = self.stopped_source()?;
        let row = source.last_row()?;
        let Some(emission) = row.emissions.get(self.emitted) else {
            return Err(WitnessMismatch::MissingRowEmission {
                emission: self.emitted,
                row_len: row.emissions.len(),
            }
            .into_fault());
        };
        let (discovery, prior) = match &emission.candidate.admission {
            &claim::Admission::Seen { discovery } => {
                let ExpansionSource::History(history) = source else {
                    return Err(
                        WitnessMismatch::SeenDiscoveryWithoutHistory { discovery }.into_fault()
                    );
                };
                let id = usize::try_from(discovery)
                    .map_err(|_| WitnessMismatch::InvalidDiscoveryId { discovery }.into_fault())?;
                let carried = self
                    .claim
                    .discovery(id)
                    .ok_or_else(|| WitnessMismatch::UnknownDiscovery { discovery }.into_fault())?;
                let candidate = carried
                    .candidate(history)
                    .ok_or_else(|| WitnessMismatch::MissingDiscoveryCandidate.into_fault())?;
                (discovery, &candidate.state)
            }
            claim::Admission::Visited => (0, &emission.candidate.state),
            claim::Admission::New
            | claim::Admission::Pruned
            | claim::Admission::BeforeInsertion => return Ok(None),
        };
        Ok(Some((discovery, self.decode(prior)?.into())))
    }

    /// What the search made of successor `at` of the failing row, for a diagnostic pass over
    /// that row. The witness holds only its own path, so most repeats are known only to the
    /// claim
    pub(in crate::check) fn standing(
        &self,
        b: Budget<'_>,
        at: u64,
        t: &List<Value>,
    ) -> R<RowStanding> {
        use claim::{ExpansionFault, Standing, SuccessorCheck};
        let row = self.last_row()?;
        let at = usize::try_from(at)
            .map_err(|_| WitnessMismatch::StandingIndexOverflow { at }.into_fault())?;
        let same = |state: &[u64]| {
            if self.same_words(b, t.iter(), state)? {
                return Ok(());
            }
            Err(recovery(
                "a different successor during the call-stack replay",
            ))
        };
        if let Some(item) = row.emissions.get(at).filter(|_| at < self.emitted) {
            same(&item.candidate.state)?;
            return Ok(if item.candidate.admission.is_repeat() {
                RowStanding::CheckedRepeat
            } else {
                RowStanding::New
            });
        }
        let later = match self.terminal()? {
            Terminal::Expansion {
                failure: ExpansionFault::Check(SuccessorCheck::Unclassified { later, .. }),
                ..
            } => at
                .checked_sub(row.emissions.len())
                .and_then(|at| later.get(at)),
            _ => None,
        };
        let Some(later) = later else {
            return Err(recovery("a successor past the compiled search's evidence"));
        };
        same(&later.state)?;
        match &later.standing {
            Standing::Repeats { representative, .. } => {
                Ok(RowStanding::Repeats(self.decode(representative)?.into()))
            }
            Standing::Visited {} => Ok(RowStanding::CheckedRepeat),
            Standing::New {} => Ok(RowStanding::New),
            // the replay found that the constraints keep it
            Standing::Pruned {} => Err(WitnessMismatch::PrunedStandingKept { at }.into_fault()),
        }
    }

    pub(in crate::check) fn candidate(
        &mut self,
        b: Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        admission: claim::Admission,
    ) -> R<()> {
        let expected = match (self.terminal()?, split) {
            (_, None)
                if self.continued.as_ref().is_some_and(|c| c.rows == 0)
                    && !matches!(self.terminal()?, Terminal::Init(_)) =>
            {
                self.history()?.roots.get(self.emitted).ok_or_else(|| {
                    WitnessMismatch::MissingInitialCandidate {
                        ordinal: self.emitted,
                    }
                    .into_fault()
                })?
            }
            (Terminal::Init(i), None) => i.checked.get(self.emitted).ok_or_else(|| {
                WitnessMismatch::MissingInitialCandidate {
                    ordinal: self.emitted,
                }
                .into_fault()
            })?,
            (
                Terminal::Expansion { .. }
                | Terminal::TemporalNext { .. }
                | Terminal::Pass(Some(_)),
                Some(slot),
            ) => {
                let row = match &self.continued {
                    Some(c) => {
                        let rows = &self.history()?.rows;
                        let row_idx = c.rows.checked_sub(1).ok_or_else(|| {
                            WitnessMismatch::MissingExpansionRow { row: 0 }.into_fault()
                        })?;
                        rows.get(row_idx).ok_or_else(|| {
                            WitnessMismatch::MissingExpansionRow { row: row_idx }.into_fault()
                        })?
                    }
                    None => self.last_row()?,
                };
                let item = row.emissions.get(self.emitted).ok_or_else(|| {
                    WitnessMismatch::MissingRowEmission {
                        emission: self.emitted,
                        row_len: row.emissions.len(),
                    }
                    .into_fault()
                })?;
                let mut cursor = Cursor(self.cursor.0);
                if let Err(actual_emission) = cursor.match_or_emission(slot, &item.occurrence)? {
                    return Err(WitnessMismatch::OccurrenceMismatch {
                        expected_action: item.occurrence.action,
                        expected_emission: item.occurrence.emission,
                        actual_action: slot,
                        actual_emission,
                    }
                    .into_fault());
                }
                check(
                    self.same_words(b, state.values(), &item.candidate.state)?,
                    || WitnessMismatch::CandidateStateMismatch {
                        emission: self.emitted,
                    },
                )?;
                let admission_ok = match &item.candidate.admission {
                    claim::Admission::Seen { discovery } => admission.repeats() == Some(*discovery),
                    claim::Admission::Visited => admission.is_repeat(),
                    other => *other == admission,
                };
                check(admission_ok, || {
                    WitnessMismatch::CandidateAdmissionMismatch {
                        emission: self.emitted,
                        expected: item.candidate.admission.clone(),
                        actual: admission,
                    }
                })?;
                self.cursor = cursor;
                self.emitted += 1;
                return Ok(());
            }
            _ => return Err(WitnessMismatch::UnexpectedCandidateStage { split }.into_fault()),
        };
        check(expected.admission == admission, || {
            WitnessMismatch::CandidateAdmissionMismatch {
                emission: self.emitted,
                expected: expected.admission.clone(),
                actual: admission,
            }
        })?;
        check(self.same_words(b, state.values(), &expected.state)?, || {
            WitnessMismatch::CandidateStateMismatch {
                emission: self.emitted,
            }
        })?;
        self.emitted += 1;
        Ok(())
    }

    pub(in crate::check) fn failed_view(
        &mut self,
        b: Budget<'_>,
        state: State<'_>,
        split: Option<u64>,
        error: &Fault,
    ) -> R<()> {
        let (fault, site) = match self.terminal()? {
            Terminal::Init(i) => {
                let claim::InitFault::Check(claim::InitialCheck::View { fault }) = &i.failure
                else {
                    return Err(
                        WitnessMismatch::UnexpectedViewFailure { stage: "initial" }.into_fault()
                    );
                };
                (*fault, 0)
            }
            Terminal::Expansion { failure, .. } => {
                let claim::ExpansionFault::Check(claim::SuccessorCheck::View { fault }) = failure
                else {
                    return Err(
                        WitnessMismatch::UnexpectedViewFailure { stage: "successor" }.into_fault(),
                    );
                };
                (*fault, warpspec_abi::GENERATED_SITE)
            }
            _ => return Err(WitnessMismatch::UnexpectedViewFailure { stage: "other" }.into_fault()),
        };
        let actual_raised = CheckRaised::of(error).and_then(CheckRaised::claimed);
        check(
            fault.site == site && actual_raised == Some(fault.raised),
            || WitnessMismatch::ViewFaultMismatch {
                expected_site: fault.site,
                actual_site: site,
                expected_raised: fault.raised,
                actual_raised,
            },
        )?;
        self.candidate(b, state, split, claim::Admission::BeforeInsertion)?;
        self.admission_fault = Some(AdmissionFault::View(fault.raised));
        Ok(())
    }

    pub(in crate::check) fn generation(&mut self, split: Option<u64>) -> R<()> {
        let Terminal::Expansion { failure, .. } = self.terminal()? else {
            return Err(WitnessMismatch::UnexpectedGenerationFailure.into_fault());
        };
        let occurrence = match failure {
            claim::ExpansionFault::Next { occurrence, .. }
            | claim::ExpansionFault::SuccessorUnassigned { occurrence, .. }
            | claim::ExpansionFault::Constraint { occurrence, .. }
            | claim::ExpansionFault::Fingerprint { occurrence, .. } => occurrence.clone(),
            _ => return Err(WitnessMismatch::UnexpectedGenerationFailure.into_fault()),
        };
        let split = split.ok_or_else(|| WitnessMismatch::MissingGenerationSplit.into_fault())?;
        if let Err(actual_emission) = self.cursor.match_or_emission(split, &occurrence)? {
            return Err(WitnessMismatch::GenerationOccurrenceMismatch {
                expected_action: occurrence.action,
                expected_emission: occurrence.emission,
                actual_action: split,
                actual_emission,
            }
            .into_fault());
        }
        Ok(())
    }

    pub(super) fn same_words<'a>(
        &self,
        b: Budget<'_>,
        values: impl Iterator<Item = &'a Value>,
        words: &[u64],
    ) -> R<bool> {
        replay_matches(b, values, &self.decode(words)?)
    }

    pub(in crate::check) fn partial_matches(
        &self,
        b: Budget<'_>,
        values: &[Option<Value>],
        state: &claim::PartialState,
    ) -> R<bool> {
        self.states.partial_matches(b, values, state)
    }
}
