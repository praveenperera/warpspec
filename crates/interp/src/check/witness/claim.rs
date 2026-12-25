//! The claim bound to the started interpreter, and each fact of it a run confirms

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use warpspec_abi::RaisedKind;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim;

use crate::error::{Fault, R};
use crate::eval::{Deferral, Machine, St};
use crate::fingerprint::State;
use crate::list::List;
use crate::live::ResolvedProps;
use crate::par;
use crate::value::{Budget, Value};

use crate::check::dfid;
use crate::check::failure::recovery;
use crate::check::judge::first_invariant;
use crate::check::report::{InitCount, Stats};
use crate::check::search::Search;
use crate::check::verdict::Raised;
use crate::check::witness::claimed::Claimed;
use crate::check::witness::cursor::{ContinueCursor, Cursor};
use crate::check::witness::words::{StateWords, replay_matches};
use crate::check::witness::{RowStanding, mismatch, require};

pub(crate) struct Lookups {
    pub registers: Option<HashMap<crate::eval::Register, Value>>,
    pub seen: SeenInput,
}

pub(crate) enum SeenInput {
    Supplied(HashSet<Vec<Value>>),
    Unused,
}

impl Lookups {
    /// A supplied pass set cannot contain a state that fails a state-only invariant
    pub(crate) fn check_pass<'p>(&self, m: &Machine<'p>, props: &ResolvedProps<'p>) -> R<()> {
        let SeenInput::Supplied(states) = &self.seen else {
            return Ok(());
        };
        if props.invariants.is_empty() || par::inv_uses_level(m.prog) || par::search_uses_impure(m)
        {
            return Ok(());
        }
        let _deferred = m.defer_as(Deferral::Verification);
        states
            .iter()
            .try_for_each(|state| require(first_invariant(m, props, St::Full(state))?.is_none()))
    }

    pub(super) fn verify(self, s: &Search<'_, '_, Claimed>) -> R<()> {
        if let Some(regs) = &self.registers {
            require(*regs == *s.m.registers.values.borrow())?;
        }
        if let SeenInput::Supplied(seen) = self.seen {
            require(
                seen.len() as u64 == s.stats.distinct
                    && s.nodes.iter().all(|n| seen.contains(n.state.as_ref())),
            )?;
            *s.m.seen_states.borrow_mut() = seen;
        }
        Ok(())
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
            Self::History(h) => h.rows.last().ok_or_else(mismatch),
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
            SearchExit::Bfs(BfsExit::Recorded(h)) => Ok(Self::Pass(Some(h))),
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
            _ => Err(mismatch()),
        }
    }
}

pub(crate) enum BoundEvidence {
    Passed {
        stats: Stats,
        initial: u64,
        lookups: Lookups,
        /// The claim itself where it holds the whole graph
        graph: Option<Box<WireReplay>>,
    },
    Witness(Box<WireReplay>),
}

/// Parent links were indexed on admission
pub(crate) struct WireReplay {
    integers: crate::IntegerPolicy,
    pub(in crate::check) claim: Box<claim::ExitClaim>,
    pub(in crate::check) expected: Stats,
    pub(in crate::check) states: StateWords,
    /// What the claim looked up while the run still has to confirm the claim, `None` once it stands
    pending: RefCell<Option<Lookups>>,
    pub(in crate::check) continued: Option<ContinueCursor>,
    pub(in crate::check) emitted: usize,
    pub(super) cursor: Cursor,
    /// Only set at the actual failed key computation, never at a failed constraint
    pub(in crate::check) view_failure: Option<RaisedKind>,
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
    /// and emissions, Init's checked states, a lasso's nodes and a complete partial state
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
                source, failure, ..
            } => {
                source_states(source, &mut add);
                match failure {
                    claim::ExpansionFault::SuccessorUnassigned { state, .. } => {
                        partial(state, &mut add);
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
                    | claim::ExpansionFault::Check(_) => {}
                }
            }
            Terminal::TemporalNext { source, .. } => source_states(source, &mut add),
            Terminal::SafetyTemporal { source, path, .. } => {
                source_states(source, &mut add);
                add(&path.initial.state);
                for step in &path.steps {
                    add(&step.state);
                }
            }
            Terminal::Cycle { source, lasso, .. } => {
                source_states(source, &mut add);
                for node in &lasso.nodes {
                    add(&node.state);
                }
            }
        }
        Ok(out)
    }

    pub(crate) fn bind(
        MatchedClaim(claim): MatchedClaim,
        states: StateWords,
        integers: crate::IntegerPolicy,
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
                seconds: 0.,
            },
            ClosingTotals::Dfid(t) => dfid::stats(&claim, t)?,
            ClosingTotals::Unavailable => return Err(mismatch()),
        };
        let mut w = Self {
            integers,
            continued: matches!(claim.outcome(), claim::SearchExit::Continue(_))
                .then(ContinueCursor::default),
            claim: Box::new(claim),
            expected,
            states,
            pending: RefCell::new(None),
            emitted: 0,
            cursor: Cursor::default(),
            view_failure: None,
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
            require(seen.len() as u64 == w.expected.distinct)?;
            if let Some(h) = history {
                require(!h.complete() || w.claim.discoveries().count() == seen.len())?;
                for (_, discovery) in w.claim.discoveries() {
                    let candidate = discovery.candidate(h).ok_or_else(mismatch)?;
                    require(seen.contains(&w.decode(&candidate.state)?))?;
                }
            }
        }
        if let Terminal::Pass(history) = terminal
            && w.continued.is_none()
        {
            if let ClosingTotals::Bfs(t) = w.claim.unverified_totals() {
                require(t.finished())?;
            }
            let recorded = history.is_some();
            return Ok(BoundEvidence::Passed {
                stats: w.stats(),
                initial: w.expected.init.ok_or_else(mismatch)?.generated,
                lookups,
                graph: recorded.then(|| Box::new(w)),
            });
        }
        *w.pending.get_mut() = Some(lookups);
        Ok(BoundEvidence::Witness(Box::new(w)))
    }

    /// Checks what the claim looked up against the search `s` that confirmed the rest of it
    pub(super) fn confirm_lookups(&self, s: &Search<'_, '_, Claimed>) -> R<()> {
        let lookups = self.pending.take().ok_or_else(mismatch)?;
        lookups.verify(s)
    }

    /// Whether a run confirmed every fact of the claim
    pub(super) fn stands(&self) -> bool {
        self.pending.borrow().is_none()
    }

    pub(in crate::check) fn terminal(&self) -> R<Terminal<'_>> {
        Terminal::of(self.claim.outcome())
    }

    /// The coverage and state dump of the claimed search, from the history it was admitted
    /// with
    pub(crate) fn graph(
        &self,
        m: &Machine<'_>,
    ) -> R<(
        Option<crate::diag::CoverageReport>,
        Option<crate::diag::DumpReport>,
    )> {
        let Some(mut graph) = crate::diag::Graph::new(m)? else {
            return Ok((None, None));
        };
        let decode = |words: &[u64]| self.decode(words);
        match self.terminal()? {
            Terminal::Pass(Some(h)) => graph.replay(m, h, false, decode)?,
            Terminal::Expansion {
                source: ExpansionSource::History(h),
                ..
            } => graph.replay(m, h, true, decode)?,
            // TLC's liveness step follows a whole row, so the row it stops on counts in full
            Terminal::TemporalNext {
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
            } => graph.replay(m, h, false, decode)?,
            Terminal::Init(_) => {}
            Terminal::Pass(None)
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
            } => {
                return Err(Fault::Internal(
                    "a compiled search that recorded no state graph".into(),
                ));
            }
        }
        graph.finish(m.prog, &self.expected)
    }

    pub(in crate::check) fn stats(&self) -> Stats {
        self.expected.clone()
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
            | Terminal::Cycle { .. } => Err(mismatch()),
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
            | Terminal::Cycle { .. } => Err(mismatch()),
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
            _ => Err(mismatch()),
        }
    }

    pub(in crate::check) fn violation(&mut self, index: usize, name: &str) -> R<()> {
        use claim::{Event, InitialCheck, Predicate, SuccessorCheck};
        let c = self.continued.as_ref().ok_or_else(mismatch)?;
        let at = self.emitted.checked_sub(1).ok_or_else(mismatch)? as u64;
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
            _ => return Err(mismatch()),
        };
        require(which.index as usize == index && which.name.as_str() == name)?;
        self.continued.as_mut().ok_or_else(mismatch)?.events += 1;
        Ok(())
    }

    pub(super) fn row_len(&self, rows: usize) -> R<usize> {
        let h = self.history()?;
        Ok(if rows == 0 {
            h.roots.len()
        } else {
            h.rows.get(rows - 1).ok_or_else(mismatch)?.emissions.len()
        })
    }

    pub(in crate::check) fn begin_row(&mut self, parent: u32) -> R<()> {
        let Some(c) = &self.continued else {
            return Ok(());
        };
        require(
            self.emitted == self.row_len(c.rows)?
                && self
                    .history()?
                    .rows
                    .get(c.rows)
                    .is_some_and(|r| r.parent == u64::from(parent)),
        )?;
        self.continued.as_mut().ok_or_else(mismatch)?.rows += 1;
        self.emitted = 0;
        self.cursor = Cursor::default();
        Ok(())
    }

    pub(in crate::check) fn prior(&self) -> R<Option<(u64, List<Value>)>> {
        let source = self.stopped_source()?;
        let row = source.last_row()?;
        let Some(emission) = row.emissions.get(self.emitted) else {
            return Err(mismatch());
        };
        let (discovery, prior) = match &emission.candidate.admission {
            &claim::Admission::Seen { discovery } => {
                let ExpansionSource::History(history) = source else {
                    return Err(mismatch());
                };
                let id = usize::try_from(discovery).map_err(|_| mismatch())?;
                let carried = self.claim.discovery(id).ok_or_else(mismatch)?;
                let candidate = carried.candidate(history).ok_or_else(mismatch)?;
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
    pub(in crate::check) fn standing(&self, at: u64, t: &List<Value>) -> R<RowStanding> {
        use claim::{ExpansionFault, Standing, SuccessorCheck};
        let row = self.last_row()?;
        let at = usize::try_from(at).map_err(|_| mismatch())?;
        let same = |state: &[u64]| {
            if self.same_words(t.iter(), state)? {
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
            Standing::Pruned {} => Err(mismatch()),
        }
    }

    pub(in crate::check) fn candidate(
        &mut self,
        state: State<'_>,
        split: Option<u64>,
        admission: claim::Admission,
    ) -> R<()> {
        let expected = match (self.terminal()?, split) {
            (_, None)
                if self.continued.as_ref().is_some_and(|c| c.rows == 0)
                    && !matches!(self.terminal()?, Terminal::Init(_)) =>
            {
                self.history()?
                    .roots
                    .get(self.emitted)
                    .ok_or_else(mismatch)?
            }
            (Terminal::Init(i), None) => i.checked.get(self.emitted).ok_or_else(mismatch)?,
            (
                Terminal::Expansion { .. }
                | Terminal::TemporalNext { .. }
                | Terminal::Pass(Some(_)),
                Some(slot),
            ) => {
                let row = match &self.continued {
                    Some(c) => {
                        let rows = &self.history()?.rows;
                        c.rows.checked_sub(1).and_then(|i| rows.get(i))
                    }
                    None => Some(self.last_row()?),
                }
                .ok_or_else(mismatch)?;
                let item = row.emissions.get(self.emitted).ok_or_else(mismatch)?;
                let mut cursor = Cursor(self.cursor.0);
                require(cursor.matches(slot, &item.occurrence)?)?;
                require(
                    self.same_words(state.values(), &item.candidate.state)?
                        && match &item.candidate.admission {
                            claim::Admission::Seen { discovery } => {
                                admission.repeats() == Some(*discovery)
                            }
                            claim::Admission::Visited => admission.is_repeat(),
                            other => *other == admission,
                        },
                )?;
                self.cursor = cursor;
                self.emitted += 1;
                return Ok(());
            }
            _ => return Err(mismatch()),
        };
        require(
            expected.admission == admission && self.same_words(state.values(), &expected.state)?,
        )?;
        self.emitted += 1;
        Ok(())
    }

    pub(in crate::check) fn failed_view(
        &mut self,
        state: State<'_>,
        split: Option<u64>,
        error: &Fault,
    ) -> R<()> {
        let (fault, site) = match self.terminal()? {
            Terminal::Init(i) => {
                let claim::InitFault::Check(claim::InitialCheck::View { fault }) = &i.failure
                else {
                    return Err(mismatch());
                };
                (*fault, 0)
            }
            Terminal::Expansion { failure, .. } => {
                let claim::ExpansionFault::Check(claim::SuccessorCheck::View { fault }) = failure
                else {
                    return Err(mismatch());
                };
                (*fault, warpspec_abi::GENERATED_SITE)
            }
            _ => return Err(mismatch()),
        };
        require(
            fault.site == site && Raised::of(error).and_then(Raised::claimed) == Some(fault.raised),
        )?;
        self.candidate(state, split, claim::Admission::BeforeInsertion)?;
        self.view_failure = Some(fault.raised);
        Ok(())
    }

    pub(in crate::check) fn generation(&mut self, split: Option<u64>) -> R<()> {
        let Terminal::Expansion { failure, .. } = self.terminal()? else {
            return Err(mismatch());
        };
        let occurrence = match failure {
            claim::ExpansionFault::Next { occurrence, .. }
            | claim::ExpansionFault::SuccessorUnassigned { occurrence, .. }
            | claim::ExpansionFault::Constraint { occurrence, .. } => occurrence.clone(),
            _ => return Err(mismatch()),
        };
        require(
            self.cursor
                .matches(split.ok_or_else(mismatch)?, &occurrence)?,
        )
    }

    pub(super) fn same_words<'a>(
        &self,
        values: impl Iterator<Item = &'a Value>,
        words: &[u64],
    ) -> R<bool> {
        replay_matches(
            Budget::outside_eval(self.integers),
            values,
            &self.decode(words)?,
        )
    }

    pub(in crate::check) fn partial_matches(
        &self,
        values: &[Option<Value>],
        state: &claim::PartialState,
    ) -> R<bool> {
        self.states
            .partial_matches(Budget::outside_eval(self.integers), values, state)
    }
}
